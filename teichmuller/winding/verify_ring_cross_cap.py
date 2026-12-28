"""Finite certificates for ring-cross-cap.md; integers and raw words only."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


def first_kernel():
    # Euler product of the motivic Hilbert series, by successive division.
    bound = 77
    h = [1, 0, 1]
    for i in range(3, bound+1):
        h.append(h[i-2]+h[i-3])
    from math import comb
    for d in range(2, 77):
        dimension = h[d]
        h = [sum((-1)**k * comb(dimension, k) * h[n-k*d]
                 for k in range(n//d+1)) for n in range(bound+1)]
    p = [1]+[0]*bound
    for i in range(1, bound+1):
        for j in range(i, bound+1):
            p[j] += p[j-i]
    cap = sum(p[:76:2])+p[77]-2*p[76]
    require((dimension, cap) == (25151081, 20644495), "weight 76")
    generators = dimension-cap
    result = [0]
    for r in range(1, 7):
        n = generators**r-sum(j*result[j] for j in range(1, r) if r % j == 0)
        quotient, remainder = divmod(n, r)
        require(quotient > 0 and not remainder, "Witt dimension")
        result.append(quotient)
    print("PASS: seed count", generators, "; dimensions at multiples:", result[1:4])


@lru_cache(None)
def segments(inside, terminal):
    # Each elementary segment is a multiset of inner letters and its last letter.
    peak = max(inside, default=0)
    if peak <= terminal:
        return (((inside, terminal),),)
    remaining = Counter(inside)
    remaining[peak] -= 1
    rows = []
    small = sorted(k for k in remaining if k < peak)
    for tail in product(*(range(remaining[k]+1) for k in small)):
        after = Counter(dict(zip(small, tail)))
        before = tuple(sorted((remaining-after).elements()))
        for rec in segments(tuple(sorted(after.elements())), terminal):
            rows.append(((before, peak),)+rec)
    return tuple(rows)


def multisets(weight, low=1):
    yield ()
    for i in range(low, weight+1):
        for more in multisets(weight-i, i):
            yield (i,)+more


def split_check(limit=13):
    checked = 0
    for inside in multisets(limit-2):
        for terminal in range(2, limit-sum(inside)+1):
            if len(inside) > 7:
                continue
            expected = Counter(w+(terminal,) for w in set(permutations(inside)))
            found = Counter()
            for row in segments(inside, terminal):
                m = len(row)
                require(m*(m+3) <= 2*(sum(inside)+terminal), "weight budget")
                words = [()]
                for mid, end in row:
                    require(max(mid, default=0) <= end, "realizable segment")
                    words = [prefix+p+(end,) for prefix in words for p in set(permutations(mid))]
                found.update(words)
            require(found == expected, ("split", inside, terminal))
            checked += 1
    print("PASS: last-maximum decomposition for", checked, "single segments.")


def obstruction():
    # Use the universal 2-step recurrence to represent rows in terms of
    # the first two. The third row is a linear combination of them.
    def determinant(r):
        a, b, c, d, e = r
        return a*c*e+2*b*c*d-c**3-a*d*d-b*b*e
    for a, b, u, v in product(range(-2, 3), repeat=4):
        r = [a, b]
        for _ in range(3):
            r.append(u*r[-1]+v*r[-2])
        require(not determinant(r), "Hankel recurrence")
    require(determinant((0, 0, 1, 0, 0)) == -1, "general numerator")
    print("PASS: the weight-11 distinction before motivic relations.")


if __name__ == "__main__":
    first_kernel()
    split_check()
    obstruction()
