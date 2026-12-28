"""Ordered stages: finite dimension certificates and rational tail estimates.

All arithmetic is exact; the optional low-weight comparison uses a finite
field only for lower bounds on a rank already bounded above in the proof.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import accumulate
from math import prod

from verify_ring_slope_upper import dimensions, require


def multiply(a, b):
    """Truncated product with exact integer coefficients."""
    return [sum(x*y for x, y in zip(a, b[i::-1])) for i in range(len(a))]


def series(limit):
    p = [1]+[0]*limit
    for k in range(1, limit+1):
        for j in range(k, limit+1):
            p[j] += p[j-k]
    prefix = list(accumulate(p))
    b = [0]+[prefix[i-1]-p[i] for i in range(1, limit+1)]
    require(min(b) >= 0, "first descent")
    return p, b


def paired(h):
    c = [0, h[0]]
    for i in range(2, len(h)):
        c.append(c[-2]+h[i-1])
    return c


def upper_partition(t):
    # Product of (1-t^j) over j>120 is at least 1-sum_{j>120} t^j.
    tail = t**121/(1-t)
    require(tail < 1, "tail")
    return 1/((1-tail)*prod(1-t**i for i in range(1, 121)))


def estimates(p):
    z, t = Q(108, 125), Q(9, 10)
    q, growth = Q(13247, 10000), Q(5009, 5000)
    require(1+(z/(1-z)-1)*upper_partition(z) < 63000, "B bound")
    require(upper_partition(t) < 780000, "P bound")
    c1 = paired(p)
    require(max(c1[w]*z**w for w in range(1, 250)) < 510, "small weights")
    require(780000*t/(1-t*t)*(z/t)**250 < 510, "large weights")
    s = [0, 0, 2, 3]
    while len(s) < 23:
        s.append(s[-2]+s[-3])
    require(q**3 < q+1 and all(s[j] >= q**j for j in (20, 21, 22)), "lower root")
    require(100*(9*Q(3, 2)**750+1500) < q**1500 and Q(3, 2) < q*q, "divisors")
    require((q*z)**82 > 63000 and (q*z/growth)**83 > 63000, "rates")
    require(growth > Q(1501, 1500) and
            Q(99, 100)*growth**1500/1500 > Q(510, 62999), "tail comparison")
    print("PASS: rational large-weight bounds, cutoffs 1/83 and 1/82.")


def trank(h, p, v):
    # The trace on words modulo the squared commutator ideal.
    reversal = list(accumulate(p[i//2] if not i % 2 else 0 for i in range(len(h))))
    parity = []
    for i, (size, tr) in enumerate(zip(h, reversal)):
        require(size >= tr and (size-tr) % 2 == 0, ("trace", i))
        parity.append((size+(-1)**i*tr)//2)
    for w in (162, 163, 164):
        cap = sum(parity[:w])-p[w]+(0 if w % 2 else p[w+1]-p[w])
        deficit = v[w]-w % 2-cap
        print("Two stages: weight, primitive, cap, deficit:", w, v[w], cap, deficit)
        if w == 163:
            require(deficit == 51776948197298192, "deficit")
    return parity


def compositions(weight):
    if weight == 0:
        yield ()
        return
    for j in range(1, weight+1):
        for tail in compositions(weight-j):
            yield (j,)+tail


def upper_coordinates(word, size):
    # Row 1 of the generic upper bidiagonal product. The monomials mark
    # jumps individually and keep all diagonal labels within a run unordered.
    current = {(0, ()): 1}
    for letter in word:
        fresh = defaultdict(int)
        for (state, monomial), value in current.items():
            for jump in (0, 1):
                if state+jump < size:
                    key = tuple(sorted(monomial+((state, jump, letter),)))
                    fresh[state+jump, key] += value
        current = fresh
    return current


def rank(rows):
    prime = 1000003
    basis = {}
    for row in rows:
        v = {k: t % prime for k, t in row.items() if t % prime}
        while v:
            j = min(v)
            x = v[j]
            if j not in basis:
                basis[j] = {k: t*pow(x, -1, prime) % prime for k, t in v.items()}
                break
            for k, t in basis[j].items():
                a = (v.get(k, 0)-x*t) % prime
                if a:
                    v[k] = a
                else:
                    v.pop(k, None)
    return len(basis)


def low_check(r, h, parity=None):
    for n in range(10):
        rows = {w: upper_coordinates(w, r) for w in compositions(n)}
        require(rank(rows.values()) == h[n], ("bidiagonal", r, n))
        if parity is not None:
            paired_rows = []
            for w, row in rows.items():
                mixed = row.copy()
                for k, value in rows[w[::-1]].items():
                    mixed[k] += (-1)**n*value
                paired_rows.append(mixed)
            require(rank(paired_rows) == parity[n], ("reversal", n))
    print("PASS: direct triangular evaluations through internal weight 9, stages", r)


def word_obstruction():
    from itertools import combinations, product
    tails = ((2,), (3,), (2, 2), (2, 3), (3, 3))
    for r in range(1, 6):
        for tail in tails:
            length = 2*r+len(tail)
            words = [(sum(bits) % 2, tuple(y for b in bits for y in ((3, 2) if b else (2, 3)))+tail)
                     for bits in product((0, 1), repeat=r)]
            for s in range(1, r+1):
                for cuts in combinations(range(length-1), s-1):
                    counts = defaultdict(int)
                    for parity, word in words:
                        start = 0
                        terms = []
                        for j in cuts+(length-1,):
                            terms.append((tuple(sorted(word[start:j])), word[j]))
                            start = j+1
                        counts[tuple(terms)] += (-1)**parity
                    require(not any(counts.values()), ("alternating pairs", r, tail, cuts))
    print("PASS: alternating word constraint for all terminal placements through five pairs.")


def construction():
    word_obstruction()
    # Sample w-2 integer pole pairs: the second pole is 0,...,w-3, the first 1.
    for w in range(3, 33):
        table = [{j: sum(q**k for k in range(j-1)) for j in range(2, w)}
                 for q in range(w-2)]
        require(rank(table) == w-2, ("two letters", w))
    for d in range(1, 121):
        for k in range(d+1):
            cost = min(k+1, (d+1)//2)
            require(cost <= (2*d+k+3)//5, ("segmentation", d, k))
    print("PASS: paired coefficient systems through weight 32, segmentation through length 120.")


def check():
    limit = 1499
    p, b = series(limit)
    v = dimensions(limit)
    estimates(p)
    construction()
    h = p
    for r in range(1, limit//83+1):
        c = paired(h)
        if r <= 3:
            low_check(r, h, trank(h, p, v) if r == 2 else None)
        last = max((w for w in range(3, limit+1) if v[w]-w % 2 <= c[w]), default=0)
        require(last < 83*r, ("paired bound", r, last))
        if r == 2:
            require(last == 162, "two-stage range")
        if r <= 5:
            print("Stages, last inconclusive weight (paired bound):", r, last)
        if r < limit//83:
            h = [x+y for x, y in zip(p, multiply(b, h))]
    print("PASS: all 83*r <= W < 1500 and two stages from 163.")


if __name__ == "__main__":
    check()
