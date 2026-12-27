"""Rational rank-two corrections for the flat circular transfer in arrow.md.

    python -B kempe/curve-rank/arrow.py
    python -B kempe/curve-rank/arrow.py 4

Only the standard library and the previous exact checks in flat.py are needed.
Polynomial lists are in ascending order. No numerical root approximations.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from observability.flat import (Arrow, add, apply, inertia, lift, linear_combination,
                                monomial, multiply, quadratic, series, solve,
                                symmetrized)
from observability.power import evaluate, recurrence


def quotient_rem(a, b):
    """Exact division in Q[z]."""
    a = add((1, a))
    q = [F(0)]*max(1, len(a)-len(b)+1)
    while len(a) >= len(b) and a != [0]:
        shift = len(a)-len(b)
        q[shift] = F(a[-1], b[-1])
        a = add((1, a), (-q[shift], [0]*shift+b))
    return q, a


def exact(a, b):
    q, r = quotient_rem(a, b)
    assert r == [0]
    return q


def derivative(a):
    return [i*v for i, v in enumerate(a) if i] or [0]


def denominator(lambdas):
    out = [F(1)]
    for x in lambdas:
        out = multiply(out, [1, -x])
    return out


def separators(den):
    """Find n-1 nonzero rational separators of the n reciprocal poles."""
    n, scale = len(den)-1, 2
    while True:
        signs = [(F(i, scale), evaluate(den[::-1], F(i, scale)))
                 for i in range(-2*scale, 2*scale+1) if i]
        signs = [(x, y) for x, y in signs if y]
        cells = [(a, b) for (a, u), (b, v) in zip(signs, signs[1:]) if u*v < 0]
        if len(cells) == n:
            cuts = [b for a, b in cells[:-1]]
            # Shrink each bracket until it is separated from every cut.
            lower = None
            for a, b in cells:
                while a in cuts or b in cuts:
                    mid = (a+b)/2
                    y = evaluate(den[::-1], mid)
                    if not y:
                        a = b = mid
                    elif y*evaluate(den[::-1], a) > 0:
                        a = mid
                    else:
                        b = mid
                bound = F(1)
                for root in cuts:
                    assert root < a or b < root
                    bound *= min(abs(root-a), abs(root-b))
                lower = bound if lower is None else min(lower, bound)
            return cuts, lower
        scale *= 2


def interpolate(xs, ys):
    out = [F(0)]
    for i, (x, y) in enumerate(zip(xs, ys, strict=True)):
        base = [F(1)]
        for j, xj in enumerate(xs):
            if i != j:
                base = multiply(base, [-xj, 1])
        out = add((1, out), (F(y, evaluate(base, x)), base))
    return out


def modular_solve(a, b, p):
    """Unique v with degree < deg(P), a*v = b mod P."""
    n = len(p)-1

    def column(poly):
        r = quotient_rem(poly, p)[1]
        return r+[0]*(n-len(r))

    columns = [column([0]*j+a) for j in range(n)]
    return solve(list(zip(*columns)), column(b))


def matrix_from_heights(den, y, heights):
    """Reconstruct the arrow in the rational moment basis of flat.py.

    y/den = sum s_i/(1-lambda_i*z); heights/den uses residues tau_i.
    The two auxiliary columns per pole have Gram
    [[(4/lambda^2 - 1)*tau, -s/2], [-s/2,tau]].
    """
    n = len(den)-1
    assert len(heights) <= n and len(y) <= n
    s = series(y, den, 2*n)
    moments = dict(enumerate(series(heights, den, 2*n)))
    padded = heights+[0]*(n-len(heights))
    # Coefficients of z^-1 and z^-2 in heights/den at infinity.
    moments[-1] = F(-padded[-1], den[-1])
    moments[-2] = F(-padded[-2]-den[-2]*moments[-1], den[-1])

    def gram(i, j, shift):
        k = i % n + j % n + shift
        if i < n and j < n:
            return 4*moments[k-2]-moments[k]
        if i >= n and j >= n:
            return moments[k]
        return -F(s[k], 2)

    size = 2*n+1
    m0, mz, mb = ([[F(0)]*size for _ in range(size)] for _ in range(3))
    for i in range(2*n):
        for j in range(2*n):
            m0[i][j] = gram(i, j, 0)
            mz[i][j] = -gram(i, j, 1)
        m0[i][-1] = m0[-1][i] = gram(i, 0, 0)
        mb[i][-1] = mb[-1][i] = gram(i, n, 0)
    m0[-1][-1] = 4*moments[-2]
    mz[-1][-1] = 4*moments[-1]
    return m0, mz, mb

class RationalBeta(Arrow):
    """Arrow with 2*(2d-2) eliminated rows; the input signal index is still d."""

    def __init__(self, d, sign):
        if d < 2 or d % 2 or sign not in (-1, 1):
            raise ValueError("Need even d>=2 and sign +/-1")
        self.d, self.sign, self.use_beta = d, sign, True
        n = self.n = 2*d-2
        p, q = recurrence(d, 2), recurrence(d, 0)
        extra = [F((-1)**i, 2+i//2) for i in range(d-2)]
        assert all(evaluate(p, 1/x) != 0 for x in extra)
        j = denominator(extra)
        self.den = den = multiply(p, j)
        assert len(den) == n+1
        roots, lower_bound = separators(den)
        b, rest = denominator(roots[:d-1]), denominator(roots[d-1:])
        c0 = multiply([-1], multiply(p, rest))
        chi = [1, 0, -4]
        s = exact(add((sign, multiply(derivative(q), p)),
                      (-sign, multiply(q, derivative(p)))), [0, 1])
        target = multiply(s, j)
        knots = [1/x for x in roots[:d-1]]
        h = interpolate(knots, [F(evaluate(target, z), evaluate(c0, z)) for z in knots])
        assert all(evaluate(h, z) != 0 for z in knots)
        k0 = exact(add((1, target), (-1, multiply(c0, h))), b)
        assert len(h) <= d-1 and len(k0) <= n
        # If T*/H' exceeds 1 at every reciprocal pole, every Gram is PD.
        # Compare the numerator of 8*eps*(T*-H') with the signed interlacer.
        baseline = multiply(b, rest)
        derivative_bound = sum(abs(v)*2**i for i, v in enumerate(derivative(den[::-1])))
        height_scale = 16
        while True:
            eps = F(1, height_scale)
            # c=c0+b*v, k=k0-h*v already give b*k+h*c=target.
            # Impose P | b*c+eps^2*chi*h*k by reducing modulo P.
            eh = multiply(chi, multiply([eps**2], h))
            v = modular_solve(add((1, multiply(b, b)), (-1, multiply(eh, h))),
                              multiply([-1], multiply(eh, k0)), p)
            c = add((1, c0), (1, multiply(b, v)))
            k = add((1, k0), (-1, multiply(h, v)))
            assert len(c) <= n+1 and len(k) <= n
            assert add((1, multiply(b, k)), (1, multiply(h, c))) == target
            even = add((1, multiply(b, c)), (1, multiply(eh, k)))
            heights = multiply([-F(1, 8*eps)], exact(even, p))
            diff = add((8*eps, heights), (-1, baseline))
            error = sum(abs(v)*2**(n-1-i) for i, v in enumerate(diff))
            if error+8*eps*derivative_bound < lower_bound:
                break
            height_scale **= 2
        self.m0, self.mz, self.mb = matrix_from_heights(
            den, multiply([sign], multiply(q, j)), heights)
        self.eps = eps
        self.w = lift(den, n)
        coeffs = [[0]*i+den[:n-i] for i in range(n)]
        self.v = ([add((-1, lift(poly, n))) for poly in coeffs]
                  + [multiply([-1, 0, 1], lift(poly, n-1)) for poly in coeffs]
                  + [self.w])
        # W^2 times the transverse slope is a single rational product.
        first = self.functional(multiply([0]+j, b), multiply([0]+j, multiply([eps], h)))
        second = self.functional(multiply([1/eps], c), k)
        self.h = symmetrized(first, second)
        self.factors = first, second

    def functional(self, u, v):
        """Represent (u + beta*v)/den in the minimizing vector coordinates."""
        n = self.n
        assert len(u) <= n+1 and len(v) <= n
        scalar = F(u[n], self.den[n]) if len(u) == n+1 else F(0)
        x = series(add((scalar, self.den), (-1, u)), self.den, n)
        y = series(add((-1, v)), self.den, n)
        vector = x+y+[scalar]
        represented = add(*zip(vector, self.v))
        expected = add((1, lift(u, n)), (1, multiply([1, 0, -1], lift(v, n-1))))
        assert represented == expected
        return vector

    def identities(self):
        """Check the two signs by exact identities in the real arc parameter u."""
        n, d = self.n, self.d
        old_w = add((1, [1]), (1, monomial(2*d)))
        target = multiply(exact(self.w, old_w), add((self.sign, [1]),
                                                    (-self.sign, monomial(2*d))))
        denom = [1, 0, 1]
        raw = [add((1, multiply(denom, c)), (1, multiply([0, 1], z)),
                   (1, multiply([1, 0, -1], beta)))
               for c, z, beta in zip(*(apply(m, self.v) for m in (self.m0, self.mz, self.mb)))]
        assert all(entry == [0] for entry in raw[:-1])
        assert raw[-1] == multiply(denom, target)
        derivative = quadratic(self.mz, self.v)
        assert derivative != [0] and quadratic(self.h, self.v) == derivative
        # Exact factor independence means symmetrizing yields rank exactly two.
        left, right = self.factors
        assert any(x*b != y*a for x, y in zip(left, right)
                   for a, b in zip(left, right))
        assert any(self.mb[-1][:-1])
        if d <= 4:
            for side in (-1, 1):
                matrix = self.matrix(F(side, 2), 0, F(side, 2))
                assert inertia([r[:-1] for r in matrix[:-1]]) == (0, 0, 2*n)
            assert inertia(self.mb) == inertia(self.h) == (1, 2*n-1, 1)
        return 2


def old_obstruction():
    """The old d=4, +beta correction cannot have rational rank <= 2."""
    g = [7, -2, 5, 0, 11, 2, 9]
    gu2 = [t for value in g for t in (value, 0)][:-1]
    numerator = multiply([0, -4, 0, -4], gu2)
    assert Arrow(4, True, 1).derivative == numerator
    # A reducible sextic over F_5 has a monic factor of degree 1, 2 or 3.
    count = 0
    for d in range(1, 4):
        for coefficients in product(range(5), repeat=d):
            rem = list(g)
            for j in range(6, d-1, -1):
                for i, c in enumerate(coefficients):
                    rem[j-d+i] -= rem[j]*c
            assert any(v % 5 for v in rem[:d])
            count += 1
    assert count == 155 and F(g[0], g[-1]) == F(7, 9)
    print("Old d=4 example: verified the derivative and all 155 degree 1..3 tests.")


def verify(degrees):
    if not __debug__:
        raise RuntimeError("Do not run with -O")
    old_obstruction()
    for d in degrees:
        for sign in (1, -1):
            alpha = Arrow(d, False, sign)
            assert alpha.identities() == 2
            gate = RationalBeta(d, sign)
            assert gate.identities() == 2
            if d <= 4:
                for signal in (alpha, gate):
                    for u in (F(-1, 2), F(0), F(2)):
                        signal.sample(u)
            print(f"d={d}, sign={sign:+}: rows a'={2*d}, beta'={2*gate.n}, "
                  f"epsilon={gate.eps}; both rational corrections have rank 2.")
    print("PASS: exact value and slope identities, pivot positivity; dense samples for d<=4.")


if __name__ == "__main__":
    parser = ArgumentParser(description="Rational rank-two identity checks")
    parser.add_argument("degrees", nargs="*", type=int)
    args = parser.parse_args()
    if any(d < 2 or d % 2 for d in args.degrees):
        parser.error("Use even d >= 2.")
    verify(args.degrees or (2, 4, 6))
