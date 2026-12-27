"""Integer checks on all arms and all settings. See README.md for the continuum step.

NumPy is used only for batches of bounded int64 operations in this module.
The optional stream of integer witnesses can instead be replayed using
only the standard library (pass --plain). It is much slower.
"""
from fractions import Fraction
from functools import lru_cache
from math import isqrt
from itertools import combinations

if __package__:
    from .lower import LIMITS, PAIRS, QC, WIN
    from .classes import RECT_MASKS
else:
    from lower import LIMITS, PAIRS, QC, WIN
    from classes import RECT_MASKS

SCALE = 1 << 45
BASE = 1 << 23
Q = 10**64
FULL = 720896
FAMILY = -1
OTHER_LIMIT = 3961  # units of 1e-12
WIN_LIMIT = 3975


def arm_signs(mask):
    return [1-2*(((mask >> i) ^ (mask >> j)) & 1) for i, j in PAIRS]


SIGNS = [arm_signs(m) for m in range(256)]
PARITY = [sum(((m & z).bit_count() % 2) << j for j, z in enumerate(RECT_MASKS))
          for m in range(256)]


def groups():
    """Triple of differences {a,b,a^b}. All absolute translations g are kept."""
    for a, b in combinations(range(1, 256), 2):
        if (a ^ b) < b:
            continue
        collision = 511 ^ (PARITY[a] | PARITY[b])
        if collision.bit_count() > 2:
            continue
        yield a, b, [g for g in range(256) if PARITY[g] & collision == collision]


def arctan_inverse(n):
    return sum(Fraction((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(50))


PI = round(Q*(16*arctan_inverse(5)-4*arctan_inverse(239)))


def sine(t):
    """Scaled by Q; 40 Taylor terms, each rounded to nearest, |t/Q| < 1.58."""
    total = current = t
    for j in range(1, 40):
        divisor = (2*j)*(2*j+1)*Q*Q
        current = (-current*t*t+divisor//2)//divisor
        total += current
    return total


def node(j, count):
    z = sine(PI*(count-2*j)//(2*count))
    u = sine(PI*(Q-z)//(4*Q))
    x = max(25*Q, min(81*Q, 25*Q + 56*u*u//Q))
    q = [(x-a*Q)*(b*Q-x) for a, b in LIMITS]
    return [isqrt((SCALE*SCALE*q[i]*q[h])//(QC[i]*QC[h]*Q**4))
            for i, h in PAIRS] + [x*SCALE//(53*Q), -SCALE, -(x*x*SCALE//(53*53*Q*Q))]


@lru_cache(None)
def mesh(count):
    if count == 256:
        return [node(j, count) for j in range(count+1)]
    half = mesh(count//2)
    return [node(j,count) if j % 2 else half[j//2] for j in range(count+1)]


def trend_rows():
    ab = [isqrt(l*h) for l, h in LIMITS]
    return [[isqrt((u*Q)**2//(QC[i]*QC[j])) for i, j in PAIRS]
            for u in (1, 53**2)], [ab[i]*ab[j] for i,j in PAIRS]


TREND, PRODUCTS = trend_rows()
TREND[0] = [x*y for x,y in zip(TREND[0], PRODUCTS)]


def dot(a, b):
    return sum(x*y for x,y in zip(a, b, strict=True))


def checked_rows(g, data):
    """Check the coefficient normalization; complete the two trend coordinates."""
    assert all(type(z) is int for row in data for z in row)
    assert 1 <= len(data) <= 37
    v = [r[:36] for r in data]
    if g == FAMILY:
        assert len(data) == 3 and all(len(r) == 39 for r in data)
        for i, u in enumerate(v):
            estimate = dot(u,u)-sum(abs(dot(u,w)) for j,w in enumerate(v) if i != j)
            assert estimate*10**6 >= 999999*SCALE**2
        rows = data
    else:
        assert 0 <= g < 256 and all(len(r) == 37 for r in data)
        assert 10**6*sum(dot(u,u) for u in v) >= 999999*SCALE**2
        rows = []
        for r in data:
            actual = [x*y for x,y in zip(r[:36], SIGNS[g])]
            rows.append(r+[(-dot(actual,col))//Q for col in TREND])
    assert sum(sum(map(abs,r)) for r in rows) <= 128*SCALE
    return rows


def lag_bound(target, count):
    # Return a STRICT cap in units of 2^-50, allowing for a possible
    # squared normalization of 0.999999, norming factor and rounding.
    # 80^2 * (22/7)^2 / (8*count^2) overestimates the interpolation loss.
    assert count in (256, 512, 1024, 2048, 4096, 8192)
    f = 1-Fraction(80**2*22**2, 8*7**2*count**2)
    return int((1 << 50)*Fraction(1,10**12) *
               (target*Fraction(999999,10**6)*f - 6))


def signed_rows(a, b, rows):
    return [[s*x for s,x in zip(SIGNS[z], r[:36])]+r[36:]
            for z in (0,a,b) for r in rows]


@lru_cache(None)
def split_mesh(count):
    import numpy as np
    a = np.asarray(mesh(count), dtype=np.int64)
    assert np.abs(a).max() <= 3*SCALE
    return a//BASE, a%BASE


def mesh_bound(a,b,g,data,count,plain=False):
    """Integer upper bound squared in units 2^-100, or None on a range guard."""
    rows = checked_rows(g,data)
    vectors = signed_rows(a,b,rows)
    if plain:
        return max(sum(((abs(dot(x,v)) >> 40)+1)**2 for v in vectors[j:j+len(rows)])
                   for x in mesh(count) for j in range(0,len(vectors),len(rows)))
    import numpy as np
    hi,lo = split_mesh(count)
    vec = np.asarray(vectors,dtype=np.int64)
    vh,vl = (vec//BASE).T, (vec%BASE).T
    # Four exact products. Do not let SCALE^2 force a 90-bit accumulator.
    first = hi @ vh
    if np.abs(first).max() >= (1 << 35):
        return None
    signed = first*BASE + (hi @ vl) + (lo @ vh) + ((lo @ vl)//BASE)
    if np.abs(signed).max() >= (1 << 44):
        return None
    # floor(true_dot / 2^23), then round the absolute bound up to units 2^40.
    units = (np.abs(signed) >> 17)+1
    # The earlier cutoff gives <= 2^27, so at most 37 squares fit in int64.
    return int((units.reshape(count+1, 3, len(rows))**2).sum(axis=2).max())


def limit(a,b,g):
    return WIN_LIMIT if g != FAMILY and tuple(sorted((g,g^a,g^b))) == WIN else OTHER_LIMIT


def verify(witnesses, plain=False):
    """Canonical enumeration prevents skips, repeated coverage or reordering."""
    from collections import Counter
    records = iter(witnesses)
    stats = Counter()
    covered = 0
    peak = 0
    for a,b,choices in groups():
        stats['classes'] += 1
        covered += len(choices)
        for idx,g in enumerate(choices):
            key, count, data = next(records)
            who = key[2]
            whole = who == FAMILY
            assert list(key[:2]) == [a,b] and ((idx == 0 and whole) or who == g)
            cap = lag_bound(limit(a,b,who),count)
            val = mesh_bound(a,b,who,data,count,plain)
            assert val is not None and val < cap**2, (key,count,val,cap)
            peak = max(peak, val*10**9//cap**2)
            stats['family' if whole else 'fixed'] += 1
            stats[count] += 1
            if tuple(sorted((g,g^a,g^b))) == WIN and not whole:
                stats['winner'] += 1
            if whole:
                break
    assert next(records,None) is None
    assert covered == FULL and stats['winner'] == 1
    print('Verified',covered,'valid triples.',dict(stats))
    print('Largest squared ratio to internal cap (floor, parts per billion):',peak)
    print('Other triples < 3.961e-9; winner < 3.975e-9.')


if __name__ == '__main__':
    import argparse
    import gzip
    import json
    if not __debug__:
        raise RuntimeError('Assertions required')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive')
    parser.add_argument('--plain', action='store_true')
    args = parser.parse_args()
    with gzip.open(args.archive,'rt',encoding='ascii') as f:
        verify(map(json.loads,f),args.plain)
