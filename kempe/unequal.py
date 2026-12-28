"""Exact unequal-ratio linkage and local exchange tests (standard library).

    python -B kempe/unequal.py

All positions are polynomials in w divided by the SAME denominator
prod(1+r_j w), unchanged by reordering. Comparing numerators certifies the
whole prescribed branch on |w|=1, not just a sample of angles. This says
nothing about assembly uniqueness, collisions or the lengths of real slots.
"""
from fractions import Fraction as Q
from itertools import product, zip_longest
from math import prod
from typing import NamedTuple


class P(tuple):
    """Polynomials over Q, constant coefficient first."""

    def __new__(cls, *coeffs):
        last = len(coeffs)
        while last > 1 and not coeffs[last-1]:
            last -= 1
        return tuple.__new__(cls, coeffs[:last])

    def __add__(self, other):
        return P(*(a+b for a, b in zip_longest(self, other, fillvalue=0)))

    def __sub__(self, other):
        return P(*(a-b for a, b in zip_longest(self, other, fillvalue=0)))

    def __mul__(self, other):
        if not isinstance(other, P):
            return P(*(other*x for x in self))
        out = [0]*(len(self)+len(other)-1)
        for i, a in enumerate(self):
            for j, b in enumerate(other):
                out[i+j] += a*b
        return P(*out)

    __rmul__ = __mul__


ONE, W = P(1), P(0, 1)


def check_product(x, y, value, den):
    """x(w) conjugate(y(w)) = value |den(w)|^2 on the unit circle."""
    n = max(len(y), len(den))

    def reverse(p):
        return P(*([0]*(n-len(p))), *reversed(p))

    assert x*reverse(y) == value*den*reverse(den)


def directions(ratios):
    """Numerators of Z_0,...,Z_N; Z_0=1, so the first is the denominator."""
    return tuple(prod((P(r, 1) if i < j else P(1, r)
                       for i, r in enumerate(ratios)), start=ONE)
                 for j in range(len(ratios)+1))


class Cell(NamedTuple):
    S: P   # S_(j-1)
    L: P   # L_j
    M: P   # M_j
    N: P   # N_j
    zin: P
    zout: P


def gaps(first, second):
    (a, A), (b, B) = first, second
    return A-b*B, B-a*A


def linkage(spec, origin=Q(2, 7)):
    """A physical chain with L_1 fixed; gaps are signed distances along lines."""
    assert spec and all(0 < r < 1 and a > 0 for r, a in spec)
    Z = directions([r for r, _ in spec])
    den = Z[0]
    cells = []
    L = origin*den
    for j, ((r, a), u, v) in enumerate(zip(spec, Z, Z[1:])):
        assert P(1, r)*v == P(r, 1)*u
        check_product(v, v, 1, den)
        S = L-r*a*u
        M = L+a*W*u
        N = L+a*(v-r*u)
        assert N == S+a*v
        assert M-N == r*a*W*v
        for rod, size in ((L-S, r*a), (M-L, a), (M-N, r*a), (N-S, a)):
            check_product(rod, rod, size**2, den)
        check_product(M-S, N-L, (1-r*r)*a*a, den)
        if j:
            prev = cells[-1]
            p, q = gaps(spec[j-1], spec[j])
            assert prev.N == L and prev.zout == u
            assert S-prev.S == p*u
            assert M-prev.M == q*W*u
        cells.append(Cell(S, L, M, N, u, v))
        L = N

    # Independently read the same endpoint from the forward marks.
    endpoint = cells[0].S+spec[-1][1]*Z[-1]
    for j in range(1, len(spec)):
        endpoint += gaps(spec[j-1], spec[j])[0]*Z[j]
    assert cells[-1].N == endpoint
    return cells


def equal_ratio(r, sizes):
    """Recover z^j and the original free-angle chain with terminal mark at N."""
    origin = Q(-3, 4)  # S_0, not L_1
    cells = linkage([(r, a) for a in sizes], origin+r*sizes[0])
    den = cells[0].zin
    assert W*(den-r*cells[0].zout) == cells[0].zout-r*den
    S = origin*den
    for j, (cell, a) in enumerate(zip(cells, sizes)):
        assert cell.S == S
        assert (cell.zout*prod([P(1, r)]*(j+1), start=ONE)
                == den*prod([P(r, 1)]*(j+1), start=ONE))
        step = a-r*sizes[j+1] if j+1 < len(sizes) else a
        S += step*cell.zout
    assert S == cells[-1].N


def basis(a, b):
    """Column coefficient pairs of D_1,D_2 after clearing the common denominator."""
    z0, z1, z2 = directions((a, b))
    columns = (z1-a*z0, z2-b*z1)
    assert all(len(v) == 3 and v[0] == 0 for v in columns)
    return tuple(v[1:] for v in columns)


def det(u, v):
    return u[0]*v[1]-u[1]*v[0]


def exchange_matrix(a, b):
    """Derive by matching w,w^2 in the two-cell translation (Cramer's rule)."""
    x, y = basis(b, a)
    d = det(x, y)
    assert d == (1-a*a)*(1-b*b)*(1-a*b) > 0
    first, second = basis(a, b)
    row1 = det(first, y)/d, det(second, y)/d
    row2 = det(x, first)/d, det(x, second)/d
    assert row1 == ((1-a*a)/(1-a*b), (a-b)/(1-a*b))
    assert row2 == ((b-a)/(1-a*b), (1-b*b)/(1-a*b))
    assert det(row1, row2) == 1
    # Weighted length energy is invariant (also for signed scale differences).
    for i, j in product(range(2), repeat=2):
        gram = (1-b*b)*row1[i]*row1[j]+(1-a*a)*row2[i]*row2[j]
        assert gram == ((1-a*a, 1-b*b)[i] if i == j else 0)
    return row1, row2


def exchange(spec, i):
    (a, A), (b, B) = spec[i:i+2]
    (u, v), (x, y) = exchange_matrix(a, b)
    out = list(spec)
    out[i:i+2] = [(b, u*A+v*B), (a, x*A+y*B)]
    assert gaps(*out[i:i+2]) == gaps(*spec[i:i+2])
    return out


def check_block(spec, i):
    """What is fixed: L_in, N_out, the incoming/outgoing axes and outside cells.
    What is not: the four pins S,M on these axes and the interior corner.
    """
    (a, A), (b, B) = spec[i:i+2]
    delta = (a-b)/(1-a*b)
    p, q = gaps(*spec[i:i+2])
    after = exchange(spec, i)
    assert exchange(after, i) == spec
    assert after[i][1] == A+delta*q and after[i+1][1] == B-delta*p
    before_cells, after_cells = linkage(spec), linkage(after)
    assert before_cells[:i] == after_cells[:i]
    assert before_cells[i+2:] == after_cells[i+2:]
    first, last = before_cells[i:i+2]
    new_first, new_last = after_cells[i:i+2]
    assert (new_first.L, new_first.zin) == (first.L, first.zin)
    assert (new_last.N, new_last.zout) == (last.N, last.zout)
    assert (new_first.N != first.N) == (a != b)
    for old, new, axis in ((first, new_first, first.zin), (last, new_last, last.zout)):
        assert new.S-old.S == delta*p*axis
        assert new.M-old.M == delta*q*W*axis

    # The two external interfaces change their signed spacings despite
    # having the very same supporting lines and adjacent outside cells.
    for j in range(len(spec)-1):
        u, v = gaps(*spec[j:j+2])
        change = delta if j == i-1 else -delta if j == i+1 else 0
        assert gaps(*after[j:j+2]) == (u+change*p, v+change*q)
    return after


def reorder(spec, word):
    for i in word:
        spec = exchange(spec, i)
    return spec


def check_boundaries():
    # The inner gaps stay (2,1); the next forward mark leaves its segment.
    a, b = Q(2, 3), Q(1, 3)
    spec = [(Q(1, 2), 3), (a, 3), (b, 3), (a, 4)]
    after = check_block(spec, 1)
    assert all(min(gaps(x, y)) > 0 for x, y in zip(spec, spec[1:]))
    assert after[1:3] == [(b, Q(24, 7)), (a, Q(15, 7))]
    assert gaps(*after[1:3]) == (2, 1)
    assert gaps(*spec[2:])[0] == b
    assert gaps(*after[2:])[0] == Q(-11, 21)
    # Merely positive old scales need not even yield positive new scales.
    assert exchange([(a, 3), (b, 1)], 0)[1][1] == Q(-1, 7)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O: assertions are the tests.")
    ratios = (Q(1, 7), Q(1, 3), Q(1, 2), Q(2, 3), Q(5, 6))
    for r in ratios:
        for n in range(1, 9):
            equal_ratio(r, [Q(3*i+8, i+2) for i in range(n)])
    for a, b in product(ratios, repeat=2):
        # Generic, coincident forward pins, coincident rear pins, embedded.
        for A, B in ((3, 3), (b, 1), (1, a)):
            check_block([(a, A), (b, B)], 0)
        check_block([(b, 5), (Q(2, 5), 4), (a, 3), (b, 3), (a, 4)], 2)
    check_boundaries()
    for triple in product(ratios, repeat=3):
        # A braid relation for the linear maps, not just one scale vector.
        for j in range(3):
            spec = [(r, Q(i == j)) for i, r in enumerate(triple)]
            assert reorder(spec, (0, 1, 0)) == reorder(spec, (1, 0, 1))
    print("Equal-ratio chains:", 8*len(ratios))
    print("Physical block exchanges:", 4*len(ratios)**2+1)
    print("Braid matrix checks:", len(ratios)**3)
    print("Exact rod, endpoint, boundary and gap tests passed.")


if __name__ == "__main__":
    main()
