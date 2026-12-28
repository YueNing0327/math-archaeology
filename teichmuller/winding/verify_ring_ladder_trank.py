"""Three shifted lines: weight-31 span and ranks beyond it.

The leading and mixed minors are tested modulo a prime. Ranks SUBTRACTED
in the mixed argument are computed over Q, not estimated modulo that prime.
See ring-ladder-trank.md. Standard library only.
"""
from collections import defaultdict
from functools import cache
from math import gcd, isqrt
from random import Random
import argparse
import verify_ring_slope_upper as lift_data

require = lift_data.require
P = lift_data.P
ORDER = 33
COUNT = 152


def bracket_int(x, y):
    # Flatten the last two columns of the 3 x 3 affine matrix row by row.
    a, b, c, d, e, f = x
    g, h, i, j, k, l = y
    return (a*i+b*k-g*c-h*e, a*j+b*l-g*d-h*f, d*k-j*e,
            (c-f)*j-(i-l)*d, (f-c)*k-(l-i)*e, e*j-d*k)


def bracket(x, y):
    return tuple(t % P for t in bracket_int(x, y))


def independent(table):
    pivots = {}
    for key, vector in table.items():
        row = list(vector)
        for j, t in enumerate(row):
            if not t:
                continue
            if j not in pivots:
                inv = pow(t, -1, P)
                pivots[j] = [x*inv % P for x in row]
                yield key
                break
            row[j:] = [(x-t*y) % P for x, y in zip(row[j:], pivots[j][j:])]


def rational_rank(rows):
    # Fraction-free elimination. Never use a modular rank as an upper bound.
    pivots = {}
    for vector in rows:
        row = list(vector)
        for j, t in enumerate(row):
            if not t:
                continue
            if j not in pivots:
                pivots[j] = row
                break
            base = pivots[j]
            tail = [x*base[j]-t*y for x, y in zip(row[j:], base[j:])]
            g = gcd(*tail) or 1
            row[j:] = [x//g for x in tail]
    return len(pivots)


@cache
def lift(w):
    b, c, dim = lift_data.lifts(w)
    mod = lift_data.reduction
    return [mod(t) for t in b], [(mod(t), i, j, w-3-i-j)
                                for (i, j), t in c.items() if t], dim


def affine(kernel, c):
    # Residues of T are (u,v,-u-v); the test row is the first row.
    s = [sum(x*y for x, y in zip(c, row)) for row in kernel]
    a, b, _, z = kernel
    return (z[0]-z[2], z[1]-z[2],
            c[0]*(a[0]-a[2])+s[3]-s[0], c[0]*(a[1]-a[2]),
            c[1]*(b[0]-b[2]), c[1]*(b[1]-b[2])+s[3]-s[1])


def probe(w, x, c, deep):
    # x = (r_0, r_1, r_2, 0); index 3 means the initial argument is 0.
    leading = [[(x[j]-x[i])**(w-1) for j in range(3)] for i in range(4)]
    yield affine(leading, c)  # exact over Z, reused in the mixed test
    if not deep:
        return
    b, cubic, _ = lift(w)
    second, third = [], []
    for i in range(4):
        powers = []
        for j in range(3):
            row = [1]
            for _ in range(w-2):
                row.append(row[-1]*(x[j]-x[i]) % P)
            powers.append(row)
        # Moments replace the internal sums over one or two residues.
        m = [sum(u*v for u, v in zip(c, column)) % P
             for column in zip(*powers)]
        second.append([sum(t*m[h]*right[w-2-h] for h, t in enumerate(b)) % P
                       for right in powers])
        third.append([sum(t*m[h]*m[g]*right[l] for t, h, g, l in cubic) % P
                      for right in powers])
    for kernel in (second, third):
        yield tuple(t % P for t in affine(kernel, c))


def period(odd, relation):
    for d in (2, 3, 4):
        terms = [(a, bracket(odd[u][h], odd[v][d-2-h]))
                 for u, v, a in relation for h in range(d-1)]
        out = tuple(sum(a*V[i] for a, V in terms) % P for i in range(6))
        if d < 4:
            require(not any(out), ("period", d, relation, out))
    return out


def samples():
    rng = Random(786)
    relations = {(w, 4, j): k for w in range(12, ORDER+1, 2)
                 for j, k in enumerate(lift_data.quadratic_kernel(w))}
    rows, jets, matrices = [], [], defaultdict(list)
    for _ in range(COUNT):
        r = rng.sample(range(-13, 14), 3)
        c = [rng.randrange(-12, 13) for _ in range(3)]
        rows.append((r[1]-r[2], r[2]-r[0]))
        odd = {w: list(probe(w, r+[0], c, w <= ORDER-3))
               for w in range(3, ORDER+1, 2)}
        jets.append(odd)
        for w, seq in odd.items():
            matrices[w, 1, 0].append(tuple(t % P for t in seq[0]))
        for k, relation in relations.items():
            matrices[k].append(period(odd, relation))
    return rows, jets, matrices


def evaluate(rows, matrices):
    return [(u*t[0]+v*t[1]) % P for (u, v), t in zip(rows, matrices)]


def leading(rows, matrices):
    generators = list(matrices)
    sectors = defaultdict(list)
    for w in range(3, ORDER+1):
        for d in range(1 if w % 2 else 2, w//3+1, 2):
            keys = [k for k in generators if k[:2] == (w, d)]
            for k in generators:
                for l in sectors.get((w-k[0], d-k[1]), []):
                    if l in generators and k >= l:
                        continue
                    keys.append((k, l))
                    matrices[k, l] = [bracket(x, y) for x, y in zip(matrices[k], matrices[l])]
            # Keeping independent physical rows suffices for lower bounds.
            table = {k: evaluate(rows, matrices[k]) for k in keys}
            sectors[w, d] = list(independent(table))
        if w <= ORDER-3 and w % 2:
            require(len(sectors[w, 3]) == lift(w)[2], ("cubic lift", w))
    return sectors


def words(w, d):
    if not d:
        if not w:
            yield ()
        return
    for i in range(3, w+1-3*(d-1), 2):
        for tail in words(w-i, d-1):
            yield (i,)+tail


def lyndon(a):
    return all(a < a[j:] for j in range(1, len(a)))


def mixed(w, d, rows, jets, matrices, sectors):
    # Right factor = longest proper Lyndon suffix.
    select = [a for a in words(w, d) if lyndon(a)]
    exact = {a: [] for a in select}
    joined = {a: [] for a in select}
    for odd, (u, v) in zip(jets, rows):
        @cache
        def ev(a, h):
            if len(a) == 1:
                return odd[a[0]][h]
            j = next(j for j in range(1, len(a)) if lyndon(a[j:]))
            if h == 0:
                return bracket_int(ev(a[:j], 0), ev(a[j:], 0))
            terms = [bracket(ev(a[:j], k), ev(a[j:], h-k)) for k in range(h+1)]
            return tuple(sum(col) % P for col in zip(*terms))

        for a in select:
            for h in (0, 2):
                t = ev(a, h)
                z = u*t[0]+v*t[1]
                if h == 0:
                    exact[a].append(z)
                joined[a].append(z % P)
        ev.cache_clear()
    for key in sectors[w, d+2]:
        upper = evaluate(rows, matrices[key])
        joined['upper', key] = [z for x in upper for z in (0, x)]
    projected = rational_rank(exact.values())
    rank = len(list(independent(joined)))
    upper_count = len(sectors[w, d+2])
    extra = rank-projected-upper_count
    print("Mixed:", w, d, "words", len(select), "rank over Q", projected,
          "joint lower", rank, "upper rows", upper_count, "gain", extra, flush=True)
    return projected, rank, extra


def check():
    rows, jets, matrices = samples()
    sectors = leading(rows, matrices)
    bounds = lift_data.dimensions(ORDER)
    for w in range(3, ORDER+1):
        counts = [len(sectors[w, d]) for d in range(1 if w % 2 else 2, w//3+1, 2)]
        total = sum(counts)
        print("Leading:", w, counts, total, "/", bounds[w], flush=True)
        if w >= 31:
            d, target = {31: (7, (49, 74, 1)), 32: (6, (84, 163, 1)),
                         33: (7, (89, 150, 3))}[w]
            result = mixed(w, d, rows, jets, matrices, sectors)
            require(result == target, ("mixed", w, result))
            total += result[-1]
        require(total == bounds[w]-{32: 1, 33: 2}.get(w, 0), ("rank", w, total))
    print("PASS: full through 31, at least 249/250 and 322/324; prime", P)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--prime", type=int, default=P)
    P = lift_data.P = parser.parse_args().prime
    require(P >= 37 and all(P % i for i in range(2, isqrt(P)+1)), "prime")
    check()
