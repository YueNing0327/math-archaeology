"""Finite-grid implementation of quartic.md. Python standard library only.

Input A in J-perp is represented by a unit horizontal direction B and latitude
alpha: A = cos(alpha) B + sin(alpha) diag(2,1,1)/sqrt(6). B has four free
entries B12, B13, B22, B23 and B11=0, B33=-B22.
"""
from bisect import bisect_left
from fractions import Fraction
from math import atan2, cos, hypot, pi, sin, sqrt

EPSILON = 0.001
STEPS = 4096
HALF_PI = pi/2
Q = (2/sqrt(6), 1/sqrt(6), 1/sqrt(6))
J = (-1, 1, 1)


def components(theta):
    if abs(theta) == HALF_PI:
        return 0., 1. if theta > 0 else -1.
    return cos(theta), sin(theta)


def determinant(matrix):
    (a, b, c), (_, d, e), (_, _, f) = matrix
    return a*(d*f-e*e) - b*(b*f-e*c) + c*(b*e-d*c)


def norm(matrix):
    return hypot(*(v for row in matrix for v in row))


class Meridian:
    def __init__(self, horizontal):
        scale = sqrt(2)*hypot(*horizontal)
        u, v, s, t = [x/scale for x in horizontal]
        self.matrix = ((0., u, v), (u, s, t), (v, t, -s))
        self.radius = hypot(s, t)
        self.coupling = u*u+v*v
        self.mix = s*(u*u-v*v)+2*t*u*v
        self.grid = [pi*(i/STEPS-0.5) for i in range(STEPS+1)]
        latitude = [self.latitude(theta) for theta in self.grid]
        past, future = latitude[:], latitude[:]
        for i in range(1, STEPS+1):
            past[i] = max(past[i-1], past[i])
            future[-1-i] = min(future[-i], future[-1-i])
        self.drop = max(a-b for a, b in zip(past, future))
        self.corrected = [(1-EPSILON)*(a+b)/2+EPSILON*theta
                          for a, b, theta in zip(past, future, self.grid)]
        assert all(x < y for x, y in zip(self.corrected, self.corrected[1:]))
        assert self.drop <= pi/3+1e-10

    def middle(self, theta):
        x, y = components(theta)
        diagonal = sqrt(1.5)*y
        lo, hi = -x*self.radius, x*self.radius
        if not self.coupling:
            return min(hi, max(lo, diagonal))
        # Interlacing brackets the middle eigenvalue. On the open interval
        # the determinant of D-lambda*I has the sign of lambda-middle.
        for _ in range(55):
            root = (lo+hi)/2
            det = ((diagonal-root)*(root*root-(x*self.radius)**2)
                   + x*x*(x*self.mix+root*self.coupling))
            if det < 0:
                lo = root
            else:
                hi = root
        return (lo+hi)/2

    def latitude(self, theta):
        x, y = components(theta)
        return atan2(y-sqrt(8/3)*self.middle(theta), x)

    def input(self, alpha):
        x, y = components(alpha)
        return [[x*entry+(y*Q[i] if i == j else 0.)
                 for j, entry in enumerate(row)] for i, row in enumerate(self.matrix)]

    def choose(self, alpha):
        if abs(alpha) == HALF_PI:
            theta = alpha
        else:
            right = bisect_left(self.corrected, alpha)
            low, high = self.corrected[right-1:right+1]
            theta = self.grid[right-1]+pi/STEPS*(alpha-low)/(high-low)
        x, y = components(theta)
        mid = self.middle(theta)
        vertical = y-sqrt(8/3)*mid
        scale = cos(alpha-atan2(vertical, x))/hypot(x, vertical)
        result = [[x*v for v in row] for row in self.matrix]
        result[0][0] += sqrt(1.5)*y
        for i in range(3):
            result[i][i] -= mid
        return [[scale*v for v in row] for row in result]

    def check(self, alpha):
        mat = self.choose(alpha)
        assert abs(determinant(mat)) < 1e-11
        component = sum(mat[i][i]*s for i, s in enumerate(J))/3
        for i in range(3):
            mat[i][i] -= component*J[i]
        a = self.input(alpha)
        assert abs(norm(a)-1.) < 1e-12
        residual = norm([[y-x for x, y in zip(row, estimate)]
                         for row, estimate in zip(a, mat)])
        assert residual < 0.505
        return residual


def main():
    # sin(pi/6+h) <= 1/2+h, pi < 22/7. The mathematical mesh bound does
    # not include floating-point roundoff in this sample implementation.
    eps = Fraction(str(EPSILON))
    extra = Fraction(22, 7)*(5*eps/6+Fraction(3, STEPS))
    assert Fraction(1, 2)+extra < Fraction(505, 1000)
    print("Analytic grid error bound below 0.505 (exact arithmetic).")
    directions = [(0, 0, 1, 0), (1, 0, 0, 0), (1, 0, 1, 0),
                  (1, 1, -1, 2), (-2, 3, 4, -1), (6, -3, 1, 2)]
    for direction in directions:
        arc = Meridian(direction)
        if direction == directions[0]:
            assert abs(arc.latitude(-pi/6)-pi/6) < 1e-12
            assert abs(arc.latitude(pi/6)+pi/6) < 1e-12
        # Include interpolation knots: the sharpest reversals can be
        # confined to a tiny range of input latitudes near the equator.
        errors = [arc.check(a) for a in arc.corrected+arc.grid]
        print(f"Direction {direction}: drop {arc.drop*180/pi:.6f} degrees, "
              f"max sampled error {max(errors):.8f}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    main()
