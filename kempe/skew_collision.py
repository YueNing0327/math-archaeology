"""Exact eight-stage skew-clock collision; see skew-collision.md.

Run with the standard library: python -B kempe/skew_collision.py
No numerical root finder or external interval package is needed.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod


# t_1 = 1. Remaining seven rates are CENTER_i * (1 + RADIUS * y_i).
CENTER = tuple(map(Q, ("102.955567098", "4.474633959", "0.563208432",
                       "0.865494892", "15.197421428", "1.593439626",
                       "65.215079985")))
ORDER = (6, 8, 5, 7, 2, 1, 4, 3)
DIM = len(CENTER)
RADIUS = Q(1, 300)
MID, STEP = Q(1, 2), Q(1, 10000)
ZERO = (0,)*DIM


def rates(y):
    return (Q(1),)+tuple(c*(1+RADIUS*d) for c, d in zip(CENTER, y))


def numerator(t):
    """P = sum over j of prod_{i<j}(lambda*s-t_i) prod_{i>j}(s+t_i).
    The keys (k,m) give the powers of s and lambda, respectively.
    """
    p = {}
    prefix = {(0, 0): 1}
    for a in t:
        # Appending a updates P <- (s+a)P + prefix.
        tmp = prefix.copy()
        for (k, m), value in p.items():
            tmp[k, m] = tmp.get((k, m), 0)+a*value
            tmp[k+1, m] = tmp.get((k+1, m), 0)+value
        p = tmp
        tmp = {}
        for (k, m), value in prefix.items():
            tmp[k, m] = tmp.get((k, m), 0)-a*value
            tmp[k+1, m+1] = tmp.get((k+1, m+1), 0)+value
        prefix = tmp
    return p


def residual(y):
    """Return the coefficient vectors of F(y, MID + STEP*u) by power of u."""
    t = rates(y)
    a = numerator(t)
    b = numerator(tuple(t[i-1] for i in ORDER))
    result = [[0]*DIM for _ in range(DIM)]
    for k, m in a.keys() | b.keys():
        value = a.get((k, m), 0)-b.get((k, m), 0)
        if value == 0:
            continue
        assert 0 <= m <= k < DIM  # highest s coefficient cancels
        for j in range(m+1):
            result[j][k] += value*comb(m, j)*MID**(m-j)*STEP**j
    return result


def apply(matrix, vector):
    return [sum(x*y for x, y in zip(row, vector)) for row in matrix]


def inverse(matrix):
    rows = [list(row)+[Q(int(i == j)) for j in range(DIM)]
            for i, row in enumerate(matrix)]
    for i in range(DIM):
        j = next(j for j in range(i, DIM) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        pivot = rows[i][i]
        rows[i] = [Q(x, pivot) for x in rows[i]]
        for j in range(DIM):
            if j != i:
                factor = rows[j][i]
                rows[j] = [x-factor*y for x, y in zip(rows[j], rows[i])]
    return [row[DIM:] for row in rows]

def preconditioner():
    base = residual(ZERO)[0]
    columns = []
    for i in range(DIM):
        unit = [int(i == j) for j in range(DIM)]
        val = residual(unit)[0]
        # Exact derivative because the residual is affine in each variable.
        columns.append([x-y for x, y in zip(val, base)])
    matrix = inverse(zip(*columns))
    for i, col in enumerate(columns):
        assert apply(matrix, col) == [int(i == j) for j in range(DIM)]
    return matrix


def contraction_bounds():
    matrix = preconditioner()
    # At y=0, the constant term of the fixed-point map is -M F(0,u).
    center = [apply(matrix, v) for v in residual(ZERO)]
    error = max(sum(map(abs, row)) for row in zip(*center))
    values = []
    for mask in range(1 << DIM):
        y = [1 if mask & (1 << j) else -1 for j in range(DIM)]
        # Store T(y,u) = y-M F(y,u), one row per coordinate of the result.
        terms = [[-x for x in apply(matrix, v)] for v in residual(y)]
        terms[0] = [x+t for x, t in zip(terms[0], y)]
        values.append(list(zip(*terms)))
    # For a fixed edge of the cube, d_j T equals half the difference
    # between the ends. The l1 coefficient sum bounds all |u| <= 1.
    lip = Q(0)
    for mask, table in enumerate(values):
        for i, polynomial in enumerate(table):
            row = 0
            for j in range(DIM):
                neighbor = values[mask ^ (1 << j)][i]
                row += sum(abs(x-y) for x, y in zip(polynomial, neighbor))
            lip = max(lip, Q(row, 2))
    return error, lip

def check_aggregate():
    # Clear the original E_j with prod_i [(t_i+s)(t_i-lambda*s)/t_i].
    # Compute the sum over the four active intervals, without using Q or P.
    def read(ts, s, lam):
        a = [x-lam*s for x in ts]
        b = [x+s for x in ts]
        return sum(prod(a[:j-1])*(b[j-1]-a[j-1])*prod(b[j:]) for j in (2, 4, 6, 8))

    for y in product((-1, 1), repeat=DIM):
        t = rates(y)
        other = tuple(t[i-1] for i in ORDER)
        vectors = residual(y)
        for u in range(-4, 5):
            lam = MID+STEP*u
            coeffs = [sum(row[k]*u**j for j, row in enumerate(vectors)) for k in range(DIM)]
            assert (1-lam)*coeffs[-1] == -2*sum((a-b)*lam**j
                                                 for j, (a, b) in enumerate(zip(t, other)))
            for s in range(1, 10):
                diff = read(t, s, lam)-read(other, s, lam)
                delta = sum(c*s**k for k, c in enumerate(coeffs))
                assert 2*diff == -(1+lam)*s*delta


def main():
    assert sorted(ORDER) == list(range(1, DIM+2)) and ORDER[0] != 1
    boxes = sorted(zip(rates([-1]*DIM), rates([1]*DIM)))
    assert boxes[0][0] > 0 and boxes[-1][1] < 185*boxes[0][0]
    assert all(b < c for (_, b), (c, _) in zip(boxes, boxes[1:]))
    check_aggregate()
    error, lip = contraction_bounds()
    assert error < Q(1, 2) and lip < Q(2, 5)
    center_error = max(map(abs, apply(preconditioner(), residual(ZERO)[0])))
    assert RADIUS*center_error/(1-lip) < Q(7, 10**10)
    print("8 distinct rates, span < 185; permutation:", ORDER)
    print("All lambda in [4999/10000,5001/10000]: displacement < 1/2, Lipschitz < 2/5.")
    print("At lambda=1/2 the rates differ from their listed centers by < 7e-10 relative.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    main()
