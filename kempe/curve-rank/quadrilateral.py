"""Exact certificates for quadrilateral.md; Python 3.10+, no third-party libraries.

Run from the repository root:
    python -B kempe/curve-rank/quadrilateral.py
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt, prod


def linear(*terms):
    size = max(len(v) for _, v in terms)
    return [sum(c*v[i] for c, v in terms if i < len(v)) for i in range(size)]


def times(*factors):
    p = [1]
    for f in factors:
        out = [0]*(len(p)+len(f)-1)
        for i, x in enumerate(p):
            for j, y in enumerate(f):
                out[i+j] += x*y
        p = out
    return p


def sym(a, b):
    assert len(a) == len(b)
    return [Q(x*v+y*u, 2) for x, y in zip(a, b) for u, v in zip(a, b)]


def difference(a, b):
    return linear((1, a), (-1, b))


def inner(a, b):
    assert len(a) == len(b)
    return sum(x*y for x, y in zip(a, b))


def read(h):
    n = isqrt(len(h))
    assert n*n == len(h)
    return [sum(val for k, val in enumerate(h) if k//n+k%n == j)
            for j in range(2*n-1)]


def frame(U, V):
    a, b, c, d = [times(*([U]*(3-i)+[V]*i)) for i in range(4)]
    E0 = difference(sym(a, c), sym(b, b))
    E2 = difference(sym(b, d), sym(c, c))
    assert not any(read(E0)) and not any(read(E2))
    return E0, E2


def gram(U, V):
    p, q = frame(U, V)
    return inner(p, p), inner(q, q), inner(p, q)


def four_matrices(U, V, roots):
    assert len(U) == len(V) and len(roots) == 4 and all(roots)
    factors = [linear((1, V), (-r, U)) for r in roots]
    target = times([-1], U, V, *factors)
    H = []
    for i, L in enumerate(factors):
        K = sym(times([-1], U, V, L), times(*factors[:i], *factors[i+1:]))
        assert read(K) == target
        H.append(K)
    E0, E2 = frame(U, V)
    P = prod(roots)
    for i, j in combinations(range(4), 2):
        x = Q(P, roots[i])-Q(P, roots[j])
        y = roots[i]-roots[j]
        assert difference(H[i], H[j]) == linear((x, E0), (y, E2))
    return H


def identity():
    # U=1,V=t represents formal homogeneous variables after dehomogenizing
    # U^3,U^2 V,U V^2,V^3. Equality of the 4x4 arrays implies the identity
    # under any equal-degree substitution by linear congruence. Each entry
    # on both sides is multi-affine in r_0,...,r_3, so 2^4 nodes suffice.
    for roots in product((-1, 1), repeat=4):
        four_matrices([1, 0], [0, 1], roots)
    print("Difference identity: all 6 pairs on 16 interpolation nodes.")


def interval():
    values = []
    for k in (8, 10):
        a, b, c = gram([0, 1, -3], [1, k, 0])
        assert a*b > c*c
        values.append((a, b, c))
        if k == 8:
            assert c < 0 and c*c*10**6 > 7**2*a*b
        else:
            assert c > 0 and c*c*10**6 > 12**2*a*b
    assert values == [(40651566, 2235004111, -2215851),
                      (99834702, 12902201539, 14690574)]
    # U=t-3t^2 and V=1+kt, each homogenized to degree 2.
    # For 8<=k<=10 the discriminant of V-rU is (k-r)^2 - 12r.
    # If r<=2: >=(8-2)^2-24. If r>=29: >=(r-10)^2-12r, increasing.
    assert (8-2)**2-24 == 12
    assert 2*(29-10)-12 > 0 and (29-10)**2-12*29 == 13
    print("Endpoint Gram triples:", [tuple(map(int, row)) for row in values])
    print("Cosine range contains [-0.007, 0.012]; discriminant > 0 outside (2, 29).")


def rectangular_example():
    U, V = [1, 0], [0, 1]
    roots = [-1, 1, 2, 3]
    assert gram(U, V) == (Q(3, 2), Q(3, 2), 0)
    H = four_matrices(U, V, roots)
    points = [(6, -1), (-6, 1), (-3, 2), (-2, 3)]
    assert all(x*y == prod(roots) and y == r
               for (x, y), r in zip(points, roots))
    for i, j in combinations(range(4), 2):
        d = difference(H[i], H[j])
        assert Q(2, 3)*inner(d, d) == sum(t*t for t in difference(points[i], points[j]))
    assert linear((16, H[2])) == linear((1, H[0]), (6, H[1]), (9, H[3]))
    print("Sextic: 6 distances and interior weights (1,6,9)/16.")


def nonrectangular_example():
    U, V = [0, 1, -3], [1, 8, 0]
    a, b, c = gram(U, V)
    roots = [-1, 1, Q(1, 2), 2*(b+c)/(a+c)]
    assert len(set(roots)) == 4 and roots[-1] > 29
    # A perpendicular pair of lines is the only trace-zero conic in the
    # pencil: the other pairing gives a line pair whose trace is nonzero.
    H = four_matrices(U, V, roots)
    assert inner(difference(H[0], H[1]), difference(H[2], H[3])) == 0
    assert inner(difference(H[0], H[2]), difference(H[1], H[3])) != 0
    for i, j, k in combinations(range(4), 3):
        x, y = difference(H[i], H[j]), difference(H[i], H[k])
        assert inner(x, x)*inner(y, y) > inner(x, y)**2
    print("Degree 12: perpendicular line pair, fourth parameter =", roots[-1])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    identity()
    interval()
    rectangular_example()
    nonrectangular_example()
