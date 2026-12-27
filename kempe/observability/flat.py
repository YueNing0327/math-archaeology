"""Exact checks of the flat Schur arrow (Python 3.11+, no external packages).

    python -B kempe/observability/flat.py
    python -B kempe/observability/flat.py 2 4 6

The 2d real rows are expressed in a rational moment basis. For each pole
p=1/lambda, take ||B||^2=1, ||A||^2=4p^2-1-r, A.B=-s/2. Coordinate j in
the first (second) group means the vector lambda^j A (lambda^j B) at
every pole. Congruence with this fixed basis preserves the Schur value.
All arc identities at the tested degrees are polynomial identities, not
interpolations. The extra inertia and dense Schur tests use rational samples.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import product
from math import comb

if __package__:
    from .power import circle, recurrence
    from .tree import inertia
else:
    from power import circle, recurrence
    from tree import inertia


def add(*terms):
    result = [F(0)]*max(len(p) for _, p in terms)
    for c, p in terms:
        if c:
            for i, value in enumerate(p):
                result[i] += c*value
    while len(result) > 1 and not result[-1]:
        result.pop()
    return result


def multiply(x, y):
    result = [F(0)]*(len(x)+len(y)-1)
    for i, u in enumerate(x):
        if u:
            for j, v in enumerate(y):
                if v:
                    result[i+j] += u*v
    return add((1, result))


def series(numerator, denominator, size):
    assert denominator[0] == 1
    values = []
    for j in range(size):
        rhs = numerator[j] if j < len(numerator) else 0
        values.append(rhs-sum(denominator[i]*values[j-i]
                              for i in range(1, min(j+1, len(denominator)))))
    return values


def monomial(k):
    return [0]*k+[1]


def lift(p, degree):
    """(1+u^2)^degree p(u/(1+u^2)), for deg p <= degree."""
    result = [0]*(2*degree+1)
    assert len(p) <= degree+1
    for j, value in enumerate(p):
        for k in range(degree-j+1):
            result[j+2*k] += value*comb(degree-j, k)
    return add((1, result))


def linear_combination(*terms):
    return [[sum(c*matrix[i][j] for c, matrix in terms) for j in range(len(row))]
            for i, row in enumerate(terms[0][1])]


def apply(matrix, vectors):
    """A constant matrix acting on a vector of polynomials."""
    return [add(*zip(row, vectors)) for row in matrix]


def quadratic(matrix, vectors):
    return add(*((1, multiply(p, q)) for p, q in zip(vectors, apply(matrix, vectors))))


def solve(matrix, rhs):
    """Exact elimination independent of the explicit polynomial minimizer."""
    rows = [list(map(F, row))+[F(z)] for row, z in zip(matrix, rhs, strict=True)]
    n = len(rows)
    assert all(len(row) == n+1 for row in rows)
    for j in range(n):
        pivot = next(i for i in range(j, n) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        diag = rows[j][j]
        rows[j] = [v/diag for v in rows[j]]
        for i, row in enumerate(rows):
            if i != j and row[j]:
                rows[i] = [x-row[j]*y for x, y in zip(row, rows[j])]
    return [row[-1] for row in rows]


def symmetrized(u, v):
    return [[(x*b+y*a)/2 for a, b in zip(u, v)] for x, y in zip(u, v)]


class Arrow:
    def __init__(self, d, use_beta, sign):
        if d < 2 or d % 2 or sign not in (-1, 1):
            raise ValueError("Need even d >= 2 and sign +/-1")
        self.d, self.use_beta, self.sign = d, use_beta, sign
        size = 2*d+1
        p, q = recurrence(d, 2), recurrence(d, 0)
        assert len(p) == d+1 and len(q) == d-1
        # sum lambda^j from sum 1/(1-z lambda) = d-z P'/P = d Q/P.
        total_numerator = add((1, [(d-i)*v for i, v in enumerate(p)]))
        assert total_numerator == [d*v for v in q]
        total = dict(enumerate(series(total_numerator, p, 2*d)))
        # Negative moments by Vieta on P: sum p_j=0, sum p_j^2.
        total[-1], total[-2] = F(0), F(-2*p[-3], p[-1])
        assert total[-2] == F(d*d, 4)
        # Residue moments are Taylor coefficients of the proper parts.
        constant = F(0) if use_beta else F(sign, p[-1])
        r = series([0] if use_beta else add((sign, monomial(d)), (-constant, p)),
                   p, 2*d)
        s = series([sign*v for v in q] if use_beta else [0], p, 2*d)

        def gram(i, j, shift=0):
            degree = i % d + j % d + shift
            if i < d and j < d:
                return 4*total[degree-2]-total[degree]-r[degree]
            if i >= d and j >= d:
                return total[degree]
            return -F(s[degree], 2)

        # Arrow = M0 + z Mz + beta Mb. Squared-norm correction is
        # 4 sum p_j(p_j+z), hence its slope vanishes.
        self.m0, self.mz, self.mb = (
            [[F(0)]*size for _ in range(size)] for _ in range(3))
        for i in range(2*d):
            for j in range(2*d):
                self.m0[i][j] = gram(i, j)
                self.mz[i][j] = -gram(i, j, 1)
            self.m0[i][-1] = self.m0[-1][i] = gram(i, 0)
            self.mb[i][-1] = self.mb[-1][i] = gram(i, d)
        self.m0[-1][-1] = constant+4*total[-2]

        # P(z)/(1-lambda*z) as a polynomial in lambda (on its d roots):
        # coefficient j is z^j * [P(z)]_{<= d-1-j}. Divide by the pivot
        # with the minus sign to obtain the first 2d entries of v.
        coeffs = [[0]*j+p[:d-j] for j in range(d)]
        self.w = add((1, [1]), (1, monomial(2*d)))
        assert self.w == lift(p, d)
        self.v = ([add((-1, lift(poly, d))) for poly in coeffs]
                  + [multiply([-1, 0, 1], lift(poly, d-1)) for poly in coeffs]
                  + [self.w])
        # v stores W times the minimizer, W=1+u^(2d).
        self.basis = [[poly[i] if i < len(poly) else 0 for poly in self.v]
                      for i in range(size)]
        self.derivative = quadratic(self.mz, self.v)
        assert 1 < len(self.derivative) <= 4*d+1
        self.h = self.correction(q, p)

    def functional(self, numerator):
        """Return l with W*l(v)=numerator(u), by matching coefficients."""
        size = 2*self.d+1
        assert len(numerator) <= size
        result = solve(self.basis, list(numerator)+[0]*(size-len(numerator)))
        assert add(*zip(result, self.v)) == add((1, numerator))
        return result

    def correction(self, q, p):
        d = self.d
        if not self.use_beta:
            # Here P^2*partial_z f = d*z*Q*(sign*z^(d-2)-8P).
            first = lift([0]+[d*v for v in q], d)
            second = lift(add((self.sign, monomial(d-2)), (-8, p)), d)
            assert multiply(first, second) == self.derivative
            return symmetrized(self.functional(first), self.functional(second))
        # Every rational polynomial of degree <=4d is a sum of two
        # products of degrees <=2d. A single product suffices over R.
        low = self.derivative[:2*d]
        high = self.derivative[2*d:] or [0]
        return linear_combination(
            (1, symmetrized(self.functional([1]), self.functional(low))),
            (1, symmetrized(self.functional(monomial(2*d)), self.functional(high))))

    def matrix(self, a, beta, z):
        return linear_combination((1, self.m0), (z, self.mz), (beta, self.mb),
                                  (a-z, self.h))

    def identities(self):
        """All real u. Derivatives fix a and beta; they are not arc derivatives."""
        d = self.d
        # On z=a=u/(1+u^2), check (1+u^2)*M(z,beta)*W*v
        # directly: pivot rows vanish, the last row gives the target.
        denom = [1, 0, 1]
        raw = [add((1, multiply(denom, c)), (1, multiply([0, 1], z)),
                   (1, multiply([1, 0, -1], b)))
               for c, z, b in zip(*(apply(m, self.v) for m in (self.m0, self.mz, self.mb)))]
        target = add((1, [1]), (-1, monomial(2*d))) if self.use_beta else monomial(d)
        assert all(row == [0] for row in raw[:-1])
        assert raw[-1] == add((self.sign, multiply(target, denom)))
        corrected = linear_combination((1, self.mz), (-1, self.h))
        assert quadratic(corrected, self.v) == [0]
        assert quadratic(self.h, self.v) == self.derivative
        # Positive pivots at both ends certify the whole closed interval,
        # because on the arc the pivot depends affinely only on z.
        for side in (-1, 1):
            endpoint = self.matrix(F(side, 2), 0, F(side, 2))
            assert inertia([row[:-1] for row in endpoint[:-1]]) == (0, 0, 2*d)
        neg, _, pos = inertia(self.h)
        rank = neg+pos
        assert 0 < rank <= (4 if self.use_beta else 2)
        assert inertia(self.mb) == (1, 2*d-1, 1)
        return rank

    def sample(self, u):
        a, beta = circle(u)
        target = self.sign*circle(u**self.d)[int(self.use_beta)]
        raw = linear_combination((1, self.m0), (a, self.mz), (beta, self.mb))
        fixed = self.matrix(a, beta, a)
        assert fixed == raw
        pivot = [row[:-1] for row in raw[:-1]]
        b = raw[-1][:-1]
        v = solve(pivot, [-x for x in b])+[F(1)]
        assert raw[-1][-1]+sum(x*y for x, y in zip(b, v[:-1])) == target
        # Take the exact affine difference on symmetric sides of z=a.
        # This changes z, but keeps the source a and beta frozen.
        h = F(1, 100)
        slope = linear_combination((1/(2*h), self.matrix(a, beta, a+h)),
                                   (-1/(2*h), self.matrix(a, beta, a-h)))
        before = sum(x*y*c for x, row in zip(v, self.mz) for y, c in zip(v, row))
        after = sum(x*y*c for x, row in zip(v, slope) for y, c in zip(v, row))
        assert after == 0
        return before


def verify(degrees):
    if not __debug__:
        raise RuntimeError("Run without -O: the tests use assertions.")
    samples = [F(i, 2) for i in range(-4, 5)]
    for d in degrees:
        ranks, nonzero = [], 0
        for use_beta, sign in product((False, True), (-1, 1)):
            gate = Arrow(d, use_beta, sign)
            ranks.append(gate.identities())
            count = sum(gate.sample(u) != 0 for u in samples)
            assert count
            nonzero += count
        print(f"d={d}: four exact value and derivative identities, interval pivots PD;"
              f" H ranks (-a,+a,-beta,+beta)={ranks};"
              f" nonzero slopes {nonzero}/{4*len(samples)} -> 0.")
    print("PASS: rational coefficient identities and sampled dense elimination.")


if __name__ == "__main__":
    parser = ArgumentParser(description="Flat Schur arrow checks")
    parser.add_argument("degrees", nargs="*", type=int, help="even degrees >= 2")
    args = parser.parse_args()
    if any(d < 2 or d % 2 for d in args.degrees):
        parser.error("Expected even degrees >= 2")
    verify(args.degrees or (2, 4, 6, 8))
