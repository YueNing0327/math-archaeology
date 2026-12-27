"""Finite checks for gap.md. Only the displayed decimal approximations use floats."""
from fractions import Fraction as Q
from itertools import combinations
from math import cos, gamma, pi, sin, sqrt
from random import Random


def inertia(matrix):
    """Exact real symmetric inertia (negative, zero, positive), by congruence."""
    a = [list(map(Q, row)) for row in matrix]
    neg = pos = 0
    while a:
        n = len(a)
        i = next((j for j in range(n) if a[j][j]), None)
        if i is None:
            ij = next(((i, j) for i, j in combinations(range(n), 2) if a[i][j]), None)
            if ij is None:
                return neg, n, pos
            i, j = ij
            # e_i -> e_i + e_j on both sides
            a[i] = [x+y for x, y in zip(a[i], a[j])]
            for row in a:
                row[i] += row[j]
        a[-1], a[i] = a[i], a[-1]
        for row in a:
            row[-1], row[i] = row[i], row[-1]
        pivot = a.pop()
        pos += int(pivot[-1] > 0)
        neg += int(pivot[-1] < 0)
        for j, row in enumerate(a):
            factor = row.pop()/pivot[-1]
            if factor:
                a[j] = [v-factor*r for v, r in zip(row, pivot)]
    return neg, 0, pos


def weighted_shift(weights, projection, d, t):
    """Congruent to M-tI. One scalar per coordinate, including repetitions."""
    return [[(w-t if i == j else 0) - (d-1)*t*z for j, z in enumerate(row)]
            for i, (w, row) in enumerate(zip(weights, projection, strict=True))]


def triple():
    projection = [[Q(i == j)-Q(1, 3) for j in range(3)] for i in range(3)]
    # The two breakpoints for the uniform design are 1/2 (twice) and 1.
    for t, expected in [(Q(1, 2), (0, 2, 1)), (Q(1), (2, 1, 0))]:
        assert inertia(weighted_shift([1]*3, projection, 2, t)) == expected
    t = Q(3, 4)
    assert 1/t == 1-Q(1, 3)+2*Q(1, 3)  # lower endpoint of the gap interval
    hits = []
    count = 0
    for a in range(13):
        for b in range(13-a):
            parts = [a, b, 12-a-b]
            neg, zero, _ = inertia(weighted_shift([Q(i, 4) for i in parts], projection, 2, t))
            assert neg+zero >= 2
            if neg < 2:
                hits.append(parts)
            count += 1
    assert len(hits) == 3 and all(sorted(p) == [0, 6, 6] for p in hits)
    print("Three vectors: B^2=1, Gamma^2=3/4, grid points", count, "equality", hits)


def blocks():
    """Use all coordinate l-subsets as blocks. Their P has rational entries."""
    rng = Random(1878)
    count = 0
    for d in range(2, 5):
        for l in range(1, d):
            indices = list(combinations(range(d), l))
            m = len(indices)
            labels = [i for group in indices for i in group]
            n = m*l
            scale = Q(d, n)
            projection = [[scale*(i == j) for j in labels] for i in labels]
            assert inertia(weighted_shift([1]*n, projection, d, Q(1,d))) == (0,d,n-d)
            assert inertia(weighted_shift([1]*n, projection, d, Q(1))) == (d,n-d,0)
            # Min over a unit y is achieved at a coordinate axis, by concavity in y_i^2.
            amin_squared = Q(l, d*d)
            target = 1/(1-Q((d-1)//l, m)+d*(d-1)*amin_squared)
            for _ in range(20):
                q = [rng.randrange(7) for _ in indices]
                if not any(q):
                    q[0] = 1
                w = [Q(m*v,sum(q)) for v in q for _ in range(l)]
                neg, zero, _ = inertia(weighted_shift(w, projection, d, target))
                assert neg+zero >= d
                t = Q(rng.randrange(1, 23), 29)
                assert all(v != t for v in w)
                # The second Schur complement is diagonal here.
                diagonal = [1-(d-1)*t*scale*sum(1/(v-t) for i,v in zip(labels,w) if i == j)
                            for j in range(d)]
                neg, zero, _ = inertia(weighted_shift(w, projection, d, t))
                assert neg == sum(v < t for v in w)+sum(v < 0 for v in diagonal)
                assert zero == diagonal.count(0)
                count += 1
    print("Block tests: inertia + universal weight inequality", count)


def circle():
    # Bound pi by Machin's formula and the alternating series.
    def arctan(n, terms):
        return sum(Q((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(terms))
    x = (16*arctan(5,8)-4*arctan(239,9))/200
    y = (16*arctan(5,9)-4*arctan(239,8))/200
    lo = (1-y*y/2) / (y-y**3/6+y**5/120) / 100
    hi = (1-x*x/2+x**4/24) / (x-x**3/6) / 100
    assert Q(134180, 100000)**2 < 1-Q(1,100)+2*lo**2
    assert 1+2*hi**2 < Q(134553, 100000)**2
    for m in (3, 8, 100, 1000):
        a = cos(pi/(2*m))/sin(pi/(2*m))/m
        print(f"circle m={m}: {sqrt(1-1/m+2*a*a):.9f} <= B/Gamma <= {sqrt(1+2*a*a):.9f}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not use -O")
    triple()
    blocks()
    circle()
    for r in (0, 1, 2, 3, 9, 99):
        d = r+1
        c = gamma(d/2)/(sqrt(pi)*gamma((d+1)/2))
        print(f"scalar r={r}: supremum B/Gamma={sqrt(1+d*(d-1)*c*c):.9f}")
