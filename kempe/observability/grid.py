"""Exact checks for the 4a by 4a pencil in grid.md (standard library).

    python -B grid.py

Rows of the grid are numbered from zero. Python variable indices are also
zero-based: x[0] is x_1, x[m] is z, followed by same-parity slack entries.
"""
from fractions import Fraction as F
from itertools import product

if __package__:
    from .tree import inertia
else:
    from tree import inertia


class Grid:
    def __init__(self, a):
        if type(a) is not int or a < 1:
            raise ValueError("a must be a positive integer")
        self.a, self.h, self.n = a, 2*a, 4*a
        h = self.h
        self.pairs = [(i, j) for i in range(h) for j in range(h-1, i, -1)]
        self.edges = [(i, j) for i, j in self.pairs if (i+j) % 2]
        self.slack = [(i, j) for i, j in self.pairs if (i+j) % 2 == 0]
        self.m, self.size = a*a, len(self.pairs)+1
        assert len(self.edges) == self.m
        self.target = dict(zip(self.edges+self.slack, range(1, self.size)))
        # L and R store variable indices, never variable values.
        self.L = [[None]*a for _ in range(h)]
        self.R = [[None]*a for _ in range(h)]
        for index, (i, j) in enumerate(self.edges):
            k = ((i+j) % h)//2  # colors 1,3,...,h-1 in columns 0,...,a-1
            assert self.L[i][k] is self.R[j][k] is None
            self.L[i][k] = self.R[j][k] = index
        for i, k in product(range(h), range(a)):
            assert (self.L[i][k] is None) != (self.R[i][k] is None)
        self.terms = {edge: list(self.monomials(*edge)) for edge in self.pairs}

    def monomials(self, i, j):
        """Terms of (AB^T + BA^T)[i,j], preserving multiplicities."""
        for left, right in ((self.L, self.R), (self.R, self.L)):
            for p, q in zip(left[i], right[j]):
                if p is not None and q is not None:
                    yield p, q

    def check_order(self):
        """Check each cross term, including the transposed product."""
        for index, edge in enumerate(self.edges):
            terms = self.terms[edge]
            assert terms.count((index, index)) == 1
            assert len(terms) <= self.a
            for p, q in terms:
                if (p, q) != (index, index):
                    assert max(p, q) > index
        for i in range(self.h):
            assert not list(self.monomials(i, i))

    def matrix(self, x, level=7):
        """The actual affine pencil, not its Schur complement."""
        if len(x) != self.size:
            raise ValueError("Wrong parameter count")
        a, h, n = self.a, self.h, self.n
        out = [[F(level) if i == j else F(0) for j in range(n)] for i in range(n)]
        for k in range(a):
            out[k][a+k] = out[a+k][k] = F(1)
        for i in range(h):
            out[h+i][h+i] += F(x[self.m])/2
        for index, (i, j) in enumerate(self.edges):
            k = ((i+j-1)//2) % a
            out[k][h+i] = out[h+i][k] = F(x[index])
            out[a+k][h+j] = out[h+j][a+k] = F(x[index])
        for (i, j), p in self.target.items():
            out[h+i][h+j] = out[h+j][h+i] = F(x[p])
        return out

    def series(self):
        """Implicit branch at x_1=t, truncated through degree D=2^m.

        This expands the actual witness; intentionally used only for a<=3.
        All right sides are quadratic with zero constant terms, so the
        coefficient of degree d uses coefficients of smaller degree only.
        """
        degree = 1 << self.m
        coeff = [[0]*(degree+1) for _ in range(self.size)]
        coeff[0][1] = 1
        for d in range(2, degree+1):
            for edge, terms in self.terms.items():
                coeff[self.target[edge]][d] = sum(
                    coeff[p][k]*coeff[q][d-k] for p, q in terms for k in range(1, d)
                )
        return coeff

    def check_branch(self, coeff):
        """Independently recover products via pairs of edges of equal color."""
        d = 1 << self.m
        for index in range(self.m+1):
            expected = 1 << index
            assert not any(coeff[index][:expected])
            assert coeff[index][expected] == 1
        totals = {edge: [0]*(d+1) for edge in self.pairs}
        nonzero = [[(k, value) for k, value in enumerate(row) if value]
                   for row in coeff]
        for p, (i, u) in enumerate(self.edges):
            for q, (v, j) in enumerate(self.edges):
                if (i+u-v-j) % self.h:
                    continue
                assert i != j
                out = totals[min(i, j), max(i, j)]
                for r, x in nonzero[p]:
                    for s, y in nonzero[q]:
                        if r+s > d:
                            break
                        out[r+s] += x*y
        for edge, row in totals.items():
            assert row == coeff[self.target[edge]]


def at_level(matrix, target):
    shifted = [row[:] for row in matrix]
    for i, row in enumerate(shifted):
        row[i] -= target
    return inertia(shifted)


def evaluate(coeff, t):
    result = []
    for row in coeff:
        value = F(0)
        for c in reversed(row):
            value = value*t+c
        result.append(value)
    return result


def example(grid, coeff):
    assert grid.edges == [(0, 3), (0, 1), (1, 2), (2, 3)]
    assert grid.slack == [(0, 2), (1, 3)]
    expected = (
        {1: 1},
        {2: 1, 10: 1, 12: 1, 14: 1, 16: 1},
        {4: 1, 12: 2, 14: 2, 16: 2},
        {8: 1, 10: 1, 12: 1, 14: 1, 16: 5},
        {16: 1},
        {5: 1, 13: 2, 15: 2},
        {5: 1, 13: 2, 15: 2},
    )
    for row, sparse in zip(coeff, expected, strict=True):
        assert {k: v for k, v in enumerate(row) if v} == sparse
    origin = grid.matrix([0]*grid.size)
    assert at_level(origin, 7) == (2, 4, 2)
    for t in (F(1, 16), -F(1, 16)):
        x = evaluate(coeff, t)
        assert x[grid.m] == F(1, 2**64)
        matrix = grid.matrix(x)
        assert at_level(matrix, 7) == (2, 0, 6)
        assert at_level(matrix, 7+F(1, 2**68)) == (2, 0, 6)
        shorter = grid.matrix(evaluate([row[:-1] for row in coeff], t))
        assert at_level(shorter, 7)[0] > 2
    print("a=2: at t=+/-1/16, z=2^-64; inertia at 7 and 7+2^-68: (2,0,6)")


def check_rectangle(r, s):
    """Compare literal dot products to the shifted indices in Section 5."""
    left = [{} for _ in range(r)]
    right = [{} for _ in range(s)]
    for i, j in product(range(r), range(s)):
        left[i][i-j] = right[j][i-j] = i*s+j
    for i, j in product(range(r), range(s)):
        actual = sorted((left[i][k], right[j][k])
                        for k in left[i].keys() & right[j].keys())
        shifts = range(max(-j, i-r+1), min(s-j, i+1))
        expected = [(i*s+j+d, (i-d)*s+j) for d in shifts]
        assert actual == expected
        index = i*s+j
        assert actual.count((index, index)) == 1
        assert all(p == q == index or max(p, q) > index for p, q in actual)


def check():
    for a in range(1, 33):
        grid = Grid(a)
        grid.check_order()
        if a > 3:
            continue
        coeff = grid.series()
        grid.check_branch(coeff)
        print(f"a={a}: n={grid.n}, parameters={grid.size}, "
              f"leading orders={[1 << i for i in range(grid.m+1)]}")
        assert at_level(grid.matrix([0]*grid.size), 7) == (a, 2*a, a)
        if a == 2:
            example(grid, coeff)
    print("Grid products and order verified for a=1..32.")
    for r, s in product(range(1, 13), repeat=2):
        check_rectangle(r, s)
    print("Rectangular cross terms verified for 1 <= r,s <= 12.")


if __name__ == "__main__":
    check()
