"""Rational certificates for drift.md. Python 3.10+, standard library.

Run: python -B kempe/curve-rank/drift.py
     python -B kempe/curve-rank/drift.py -1/1000

No floating-point eigenvalue, grid maximum or approximate singularity test.
The two A+sJ pencils give explicit *feasible* errors at their exact positive
determinant roots. They need not be the optimal approximants at finite epsilon.
The minimax intervals use independent analytic inequalities, given below.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations_with_replacement
import sys


@dataclass(frozen=True)
class RootTwo:
    """a + b sqrt(2), using rational arithmetic including for sign tests."""
    a: F
    b: F = F(0)

    def __add__(self, other):
        if isinstance(other, RootTwo):
            return RootTwo(self.a+other.a, self.b+other.b)
        return RootTwo(self.a+other, self.b)

    __radd__ = __add__

    def __neg__(self):
        return RootTwo(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if isinstance(other, RootTwo):
            return RootTwo(self.a*other.a+2*self.b*other.b,
                           self.a*other.b+self.b*other.a)
        return RootTwo(self.a*other, self.b*other)

    __rmul__ = __mul__

    def sign(self):
        a, b = self.a, self.b
        if a*b >= 0:
            return (a+b > 0) - (a+b < 0)
        # a and b have opposite signs; compare their absolute contributions.
        return 1 if (a > 0) == (a*a > 2*b*b) else -1


def sign(value):
    if isinstance(value, RootTwo):
        return value.sign()
    return (value > 0) - (value < 0)


I = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
R = RootTwo(F(0), F(1, 2))
# Swap the middle coordinate with (1,0,1)/sqrt(2); fix (1,0,-1)/sqrt(2).
SWAP = ((F(1, 2), R, -F(1, 2)), (R, 0, R), (-F(1, 2), R, F(1, 2)))


def direction(e):
    a = 5*e**3/16
    b = -e/2-5*e**3/4
    return ((0, a, F(1, 2)), (a, -1, b), (F(1, 2), b, e**2))


def trajectory(matrix, e):
    """Coefficients in increasing degree, by multiplying (1,t,t^2+e*t^3)."""
    factors = ((1,), (0, 1), (0, 0, 1, e))
    result = [F(0)] * 7
    for i, row in enumerate(matrix):
        for j, entry in enumerate(row):
            for k, left in enumerate(factors[i]):
                for l, right in enumerate(factors[j]):
                    result[k+l] += entry*left*right
    return result


def evaluate(coefficients, t):
    value = 0
    for a in reversed(coefficients):
        value = value*t+a
    return value


def combine(A, J, s):
    return [[A[i][j]+s*J[i][j] for j in range(3)] for i in range(3)]


def determinant(A):
    a, b, c = A[0]
    d, f, g = A[1]
    h, i, j = A[2]
    return a*(f*j-g*i)-b*(d*j-g*h)+c*(d*i-f*h)


def cubic(A, J):
    """Exact coefficients of det(A+sJ), not assumed monic."""
    c0, c3 = determinant(A), determinant(J)
    plus, minus = (determinant(combine(A, J, s)) for s in (1, -1))
    c1 = (plus-minus)*F(1, 2)-c3
    c2 = (plus+minus)*F(1, 2)-c0
    coeff = (c0, c1, c2, c3)
    for s in (F(-7, 4), F(5, 3)):
        assert sign(evaluate(coeff, s)-determinant(combine(A, J, s))) == 0
    return coeff


def root_interval(coefficients, right):
    """Positive root in a rational bracket, with either orientation."""
    a, b = F(0), F(right)
    initial = sign(coefficients[0])
    assert initial and initial*sign(evaluate(coefficients, b)) <= 0
    if not sign(evaluate(coefficients, b)):
        return b, b
    for _ in range(72):
        mid = (a+b)/2
        value = sign(evaluate(coefficients, mid))
        if value == 0:
            return mid, mid
        if value == initial:
            a = mid
        else:
            b = mid
    assert sign(evaluate(coefficients, a))*sign(evaluate(coefficients, b)) < 0
    return a, b


def check_origin():
    J = direction(F(0))
    for i in range(3):
        for j in range(3):
            assert not sign(sum(SWAP[i][k]*SWAP[k][j] for k in range(3))-I[i][j])
            assert sum(J[i][k]*J[k][j] for k in range(3)) == (
                (1 if i == 1 else F(1, 4)) if i == j else 0)
    for A, target in ((I, (1, -1, -F(1, 4), F(1, 4))),
                      (SWAP, (-1, F(1, 2), -F(1, 2), F(1, 4)))):
        assert all(not sign(a-b) for a, b in zip(cubic(A, J), target))
    # det(SWAP+sJ_0) = (s/2-1)(1+s^2/2): one real root, s=2.
    assert sign(determinant(combine(SWAP, J, 2))) == 0
    assert determinant(combine(I, J, 1)) == 0
    # Both matrices at those roots have rank two.
    for A, s, j in ((I, 1, 2), (SWAP, 2, 1)):
        H = combine(A, J, s)
        assert sign(H[0][0]*H[j][j]-H[0][j]*H[j][0]) != 0


def check_coefficients(e):
    for i, j in combinations_with_replacement(range(3), 2):
        M = [[int((k, l) in ((i, j), (j, i))) for l in range(3)] for k in range(3)]
        g = trajectory(M, e)
        assert g[6] == e*g[5]/2
        assert g[5]-2*e*g[4]+2*e*e*g[3] == 4*e**3*M[0][2]
        s = 2*M[0][2]
        # Inverse formulas for M - s J_0.
        assert M[0][0] == g[0] and 2*M[0][1] == g[1]
        assert M[1][1]+s == g[2] and 2*M[1][2] == g[3]-e*s
        assert M[2][2] == g[4]-e*g[3]+e*e*s
    g = trajectory(direction(e), e)
    # T_5 = 16t^5 - 20t^3 + 5t.  |t^6 - (5/2)t^4| <= 3/2.
    assert g == [0, F(5, 8)*e**3, 0, -F(5, 2)*e**3,
                 -F(5, 2)*e**4, 2*e**3, e**4]
    # At this endpoint both terms have the same sign: the bound is exact.
    endpoint = -sign(e)
    assert abs(evaluate(g, endpoint)) == abs(e)**3*(F(1, 8)+F(3, 2)*abs(e))


def finite_bounds(e, signed):
    """Bounds on worst best error / |e|^3 for 0 < |e| <= 1/8.

    Upper: ||J_e-J_0||_op <= delta by row sums. J_e still has one
    negative eigenvalue. A PSD contraction hits singularity by s=1,
    using entry (1,1) (indices 0..2). For any symmetric contraction the
    real cubic has a root with |s| <= 1/(1/2-delta).

    Lower: set u=|e|, M=H-A, eta=||trajectory(M)||_inf, s=2*M[0][2].
    In the Chebyshev expansion sum c_j T_j, |c_j|<=2 eta by integration,
    |c_5|<=eta by alternation of the odd part (degree <=5), and
    c_6=e*c_5/4 by the coefficient identity. Therefore
      |g_1|<=13 eta, |g_2|<21 eta, |g_3|<=28 eta,
      |g_4|<=(16+12u)eta, |g_5|<=16 eta, |g_0|<=eta.
    The inverse formulas imply |s| <= (8+16u+40u^2)eta/u^3 and
      ||M-sJ_0||_op <= (u/2+u^2)|s|+42 eta   (row sums).
    For A=I, sigma_min(A+sJ_0)>=1-|s|. For A=SWAP it is >=1-|s|/2:
    the two-dimensional block has eigenvalues -s/4 +/- sqrt(1+9s^2/16)
    and the third value is 1-s/2. H is singular, so these lower bounds
    cannot exceed ||M-sJ_0||_op. This gives the left endpoint below.
    """
    u = abs(e)
    delta = u/2+u*u+5*u**3/4
    assert 0 < u <= F(1, 8) and delta < F(1, 2)
    J, J0 = direction(e), direction(F(0))
    assert max(sum(abs(x-y) for x, y in zip(a, b))
               for a, b in zip(J, J0)) <= delta
    kappa = F(1, 2) if signed else F(1)
    lower = 1/((kappa+u/2+u*u)*(8+16*u+40*u*u)+42*u**3)
    upper = (F(1, 8)+F(3, 2)*u)/(F(1, 2)-delta if signed else F(1))
    return lower, upper


def display(interval, places=12):
    """Decimal endpoints rounded outwards using integers only."""
    scale = 10**places
    lo, hi = interval
    a, b = lo*scale//1, -((-hi)*scale//1)
    return (f"[{a//scale}.{a%scale:0{places}d}, "
            f"{b//scale}.{b%scale:0{places}d}]")


def example(e):
    check_coefficients(e)
    print("epsilon =", e, "  errors below divided by |epsilon|^3")
    for signed, A in ((False, I), (True, SWAP)):
        coeff = cubic(A, direction(e))
        assert sign(coeff[3]) > 0
        if signed:
            # A positive root exists by opposite endpoint signs. At every
            # positive root the leading 2x2 minor is strictly negative.
            assert sign(coeff[0]) < 0 and sign(evaluate(coeff, 4)) > 0
            interval = root_interval(coeff, 4)
        else:
            # Inertia of J_e gives exactly one positive root for A=I.
            assert sign(coeff[0]) > 0
            interval = root_interval(coeff, 1)
        assert interval[0] > 0
        feasible = tuple(s*(F(1, 8)+F(3, 2)*abs(e)) for s in interval)
        worst = finite_bounds(e, signed)
        assert worst[0] <= feasible[1] and feasible[0] <= worst[1]
        print(" signed" if signed else " PSD   ", "s", display(interval),
              "feasible", display(feasible), "minimax", display(worst))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    check_origin()
    values = [F(t) for t in sys.argv[1:]] or [
        F(1, 8), -F(1, 8), F(1, 100), -F(1, 100), F(1, 10**5), -F(1, 10**9)]
    for e in values:
        if not 0 < abs(e) <= F(1, 8):
            raise SystemExit("Require 0 < |epsilon| <= 1/8, e.g. 1/100 or -1/100")
        example(e)
