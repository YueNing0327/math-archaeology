"""Exact single-root chain checks for dual-chain.md (standard library).

Run python -B kempe/observability/dual_chain.py in the repository root.
"""
from fractions import Fraction as F
from math import comb

if __package__:
    from .tree import inertia
else:
    from tree import inertia


def form(m):
    if type(m) is not int or m < 1:
        raise ValueError("Need a positive integer m")
    q = 2*m
    diagonal = [comb(q, i) for i in range(q+1)]
    a = [comb(m, i//2) if i % 2 == 0 else 0 for i in range(q+1)]
    j = [[(d if i == k else 0)-a[i]*a[k] for k in range(q+1)]
         for i, d in enumerate(diagonal)]
    return diagonal, a, j


def pencil(m, x, y):
    """Literal affine matrix (2), with rows numbered 0,...,2m+1."""
    x, y = F(x), F(y)
    n = 2*m+2
    out = [[F(0)]*n for _ in range(n)]
    for i, row in enumerate(form(m)[2]):
        for k, value in enumerate(row):
            out[i+1][k+1] += (1-y)*value
            out[i][k+1] -= x*value
            out[i+1][k] -= x*value
            out[i][k] += y*value
    out[-1][-1] += 1-y
    return out


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def solve(matrix, rhs):
    """Independent rational elimination for the Schur coefficients."""
    n = len(rhs)
    rows = [list(map(F, row))+[F(x)] for row, x in zip(matrix, rhs, strict=True)]
    for k in range(n):
        p = next(i for i in range(k, n) if rows[i][k])
        rows[k], rows[p] = rows[p], rows[k]
        rows[k] = [value/rows[k][k] for value in rows[k]]
        for i in range(n):
            if i != k and rows[i][k]:
                rows[i] = [u-rows[i][k]*v for u, v in zip(rows[i], rows[k])]
    return [row[-1] for row in rows]


def check_origin(m):
    q = 2*m
    diagonal, a, j = form(m)
    poly = [0]*(2*q+1)
    for i, row in enumerate(j):
        for k, value in enumerate(row):
            poly[i+k] += value
    assert not any(poly)
    h = [row[:] for row in j]
    h[-1][-1] += 1
    matrix = pencil(m, 0, 0)
    assert [row[1:] for row in matrix[1:]] == h
    assert inertia(matrix) == (1, 1, q)
    e = [0]*q+[1]
    g = j[0][1:]+[0]
    diagonal[-1] += 1
    rho = sum(F(x*x, d) for x, d in zip(a, diagonal))
    h_e, h_g = solve(h, e), solve(h, g)
    assert 1-dot(e, h_e) == F(1, 2)+1/(4*(rho-1)) > 0
    assert dot(e, h_g) == dot(g, h_e) == 0
    assert dot(g, h_g) == sum(F(comb(m, k)**2, comb(q, 2*k-1))
                               for k in range(1, m+1)) > 0


def check_point(m, x, y, expected):
    matrix = pencil(m, x, y)
    s = x/(1-y)
    u = (y-y*y-x*x)/(1-y)**2
    q, h = 2*m, 2*m+1
    r = [s**i for i in range(q+1)]
    g = [dot(row, r) for row in form(m)[2][1:]]+[0]
    cross = [u*value for value in g]
    cross[-1] += s**h
    v = r+[s**h]
    transformed = [dot(row, v)/(1-y) for row in matrix]
    assert dot(v, transformed) == s**(2*h)
    assert transformed[1:] == cross
    k = [[value/(1-y) for value in row[1:]] for row in matrix[1:]]
    assert inertia(k) == (1, 0, q)
    phi = s**(2*h)-dot(cross, solve(k, cross))
    assert phi != 0 and (phi > 0) == (expected[0] == 1)
    assert inertia(matrix) == expected


def check():
    if not __debug__:
        raise RuntimeError("Run without -O to enable exact checks")
    for m in range(1, 11):
        check_origin(m)
        for t in (F(1, 4), -F(1, 4)):
            # A point on the exact circle, not the claimed polynomial arc.
            check_point(m, t/(1+t*t), t*t/(1+t*t), (1, 0, 2*m+1))
    print("m=1..10: null polynomial, inertia, Schur coefficients and circle points OK")
    for t in (F(1, 4), -F(1, 4), F(1, 32), -F(1, 32)):
        check_point(1, t, t*t, (1, 0, 3))
        x, y = t-t**3/2, t*t
        assert y-y*y-x*x == -t**6/4
        check_point(2, x, y, (1, 0, 5))
        check_point(2, t, y, (2, 0, 4))
    print("n=6: cubic (1,0,5), quadratic truncation (2,0,4) at +/-1/4 and +/-1/32")


if __name__ == "__main__":
    check()
