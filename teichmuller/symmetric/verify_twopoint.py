"""Outward-rounded certificate for the fixed-boundary a=1/4 -> b=1/2 example.

Run with Python 3.10+; only the standard library is used.  All displayed
parameters are exact rationals.  No floating point operations or stored samples.
This checks the numerical hypotheses of the cylinder comparison, not novelty.
"""

import argparse
from fractions import Fraction
from math import factorial, isqrt


SCALE = 10**30
GRID = 16384  # subintervals of [0, pi/2]
BOUNDARY_GRID = 4096


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


class Interval:
    """[lo, hi] / SCALE, with exact integer endpoints."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi

    def __add__(self, other):
        if isinstance(other, int):
            return Interval(self.lo + other*SCALE, self.hi + other*SCALE)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if isinstance(other, int):
            if other < 0:
                return Interval(self.hi*other, self.lo*other)
            return Interval(self.lo*other, self.hi*other)
        corners = (self.lo*other.lo, self.lo*other.hi,
                   self.hi*other.lo, self.hi*other.hi)
        return Interval(min(corners)//SCALE, -((-max(corners))//SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, int):
            require(other > 0, "nonpositive divisor")
            return Interval(self.lo//other, -((-self.hi)//other))
        require(other.lo > 0, "denominator not certified positive")
        return self * Interval(SCALE**2//other.hi, -((-SCALE**2)//other.lo))

    def sqrt(self):
        require(self.lo >= 0, "negative radicand")
        return Interval(isqrt(self.lo*SCALE), isqrt(self.hi*SCALE) + 1)

    def magnitude(self):
        return max(abs(self.lo), abs(self.hi))


def enclose(number):
    scaled = Fraction(number) * SCALE
    n, d = scaled.numerator, scaled.denominator
    return Interval(n//d, -((-n)//d))


def at_most(raw):
    return Interval(0, raw)


def format_bound(raw, upper=True, digits=16):
    unit = SCALE // 10**digits
    rounded = -((-raw)//unit) if upper else raw//unit
    return f"{rounded//10**digits}.{rounded%10**digits:0{digits}d}"


def arctangent_reciprocal(q):
    # Alternating-series bound after an even number of terms.
    partial = sum(Fraction((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(32))
    return enclose(partial) + at_most(enclose(Fraction(1, 65*q**65)).hi)


PI = 16*arctangent_reciprocal(5) - 4*arctangent_reciprocal(239)
ONE = enclose(1)


def sine_cosine(x):
    # Nested Taylor polynomials of degrees 45 and 44; Lagrange remainders
    # bounded by 4^45/45! (also dominates 4^46/46!) for |x| <= 4.
    require(x.magnitude() <= 4*SCALE, "angle outside Taylor domain")
    square = x*x
    sine = cosine = ONE
    for k in range(44, 0, -2):
        sine = 1 - square*sine / (k*(k+1))
        cosine = 1 - square*cosine / (k*(k-1))
    error = enclose(Fraction(4**45, factorial(45))).hi
    remainder = Interval(-error, error)
    return x*sine + remainder, cosine + remainder


def exponential(x):
    require(0 <= x.lo <= x.hi, "negative exponential argument")
    # Small radii may have 4L > 10. Reduce the argument before Taylor.
    squarings = 0
    while x.hi > 10*SCALE:
        x = x/2
        squarings += 1
    value = ONE
    for k in range(80, 0, -1):
        value = 1 + x*value/k
    # exp(10) < 3^10, all Taylor terms nonnegative.
    value += at_most(enclose(Fraction(3**10 * 10**81, factorial(81))).hi)
    for _ in range(squarings):
        value = value*value
    return value


def agm(b):
    arithmetic, geometric = ONE, b
    for _ in range(10):
        arithmetic, geometric = ((arithmetic + geometric)/2,
                                  (arithmetic*geometric).sqrt())
    # The exact arithmetic and geometric iterates bracket their common limit.
    return Interval(geometric.lo, arithmetic.hi)


def boundary_minimum(terms, curvature):
    """Lower bound for Re P' (or Re Q'), returned as a scaled integer.

    At either end of the cylinder Re P' = 1 + sum n*c*cos(n*t).
    This function is even, pi-periodic and has second derivative bounded by
    sum n^3*abs(c). Subtract the linear interpolation error, then use the
    minimum principle for the harmonic real part on the compact cylinder.
    """
    step = PI/(2*BOUNDARY_GRID)
    sine_step, cosine_step = sine_cosine(2*step)
    sine, cosine = enclose(0), ONE
    minimum = SCALE  # The mean of the exact trigonometric polynomial is 1.
    for _ in range(BOUNDARY_GRID+1):
        value = ONE
        sn, cn = sine, cosine
        for n, _, coefficient in terms:
            value += n*coefficient*cn
            sn, cn = sn*cosine + cn*sine, cn*cosine - sn*sine
        minimum = min(minimum, value.lo)
        sine, cosine = (sine*cosine_step + cosine*sine_step,
                        cosine*cosine_step - sine*sine_step)
    return minimum - (step*step*curvature/8).hi


class Cylinder:
    """Boundary coordinates and rigorous derivative and quadrature bounds."""

    def __init__(self, radius, coefficients, step, label="cylinder", boundary_floor=False):
        r = enclose(radius)
        r = r*r
        self.r = r
        self.normalizer = agm((1-r*r).sqrt())
        self.width = PI*self.normalizer / (4*agm(r))  # mu(radius^2)/2
        self.min_speed = self.normalizer / (1+r)
        # t' = normalizer * D^(-1/2), D = 1 - 2r cos(2 phi) + r^2.
        # D >= (1-r)^2; |D'| <= 4r and |D''| <= 8r.
        ratio = 4*r / ((1-r)*(1-r))
        speed = self.normalizer / (1-r)
        second = speed*ratio/2
        third = speed*(3*ratio*ratio/4 + ratio)
        # Trapezoid error for every prefix of the grid (length <= pi/2).
        angle_error = PI*step*step*third/24
        self.scale = 1+r*r
        self.angle = enclose(0)
        self.previous_speed = None
        self.step = step

        # Boundary value of P(L+i t) or Q(L+i t):
        # L+i t + sum c_n [tanh(2nL) cos(2nt) + i sin(2nt)].
        # The j-th derivative in t has norm at most M_j below.
        factor = exponential(4*self.width)
        power = ONE
        self.terms = []
        first, second_order, third_order = ONE, enclose(0), enclose(0)
        for j, decimal in enumerate(coefficients, start=1):
            coefficient = enclose(decimal)
            power = power*factor
            amplitude = coefficient*(1 - 2*ONE/(power+1))
            n = 2*j
            self.terms.append((n, amplitude, coefficient))
            size = at_most(coefficient.magnitude())
            first += n*size
            second_order += n**2*size
            third_order += n**3*size
        # Store only a proven lower bound; 2-first is not an enclosure of P'.
        self.slope_floor = 2*SCALE - first.hi
        if boundary_floor:
            self.slope_floor = max(self.slope_floor, boundary_minimum(self.terms, third_order))
            require(self.slope_floor > 0, f"{label} univalence not certified: "
                    "neither coefficient sum nor boundary minimum proves Re derivative > 0")
        else:
            require(self.slope_floor > 0, f"{label} univalence bound failed: "
                    f"sum 2j|c_j| upper bound = {format_bound(first.hi-SCALE)} (need < 1)")
        # Bounds on the composed boundary curve B(t(phi)), via the chain rule.
        curve_second = second_order*speed*speed + first*second
        curve_third = (third_order*speed*speed*speed
                       + 3*second_order*speed*second + first*third)
        # Evaluate at trapezoid angles first. Lipschitz bounds move to the true
        # node values. Linear interpolation of curve and first derivative has
        # errors <= step^2/8 times |curve''| and |curve'''| respectively.
        self.value_error = first*angle_error + step*step*curve_second/8
        self.slope_error = second_order*speed*angle_error + step*step*curve_third/8

    def sample(self, cosine):
        speed = self.normalizer / (self.scale - 2*self.r*cosine).sqrt()
        if self.previous_speed is not None:
            self.angle += self.step*(self.previous_speed + speed)/2
        self.previous_speed = speed
        sine, cosine = sine_cosine(2*self.angle)
        sn, cn = sine, cosine
        real, imag, dx, dy = self.width, self.angle, enclose(0), ONE
        for n, amplitude, coefficient in self.terms:
            real += amplitude*cn
            imag += coefficient*sn
            dx -= n*amplitude*sn
            dy += n*coefficient*cn
            sn, cn = sn*cosine + cn*sine, cn*cosine - sn*sine
        return real, imag, dx*speed, dy*speed


SOURCE = ("0.28396133624021763", "0.02472757171074206", "0.003055485153535901",
          "0.00044268628994630066", "0.00007026271070148326",
          "0.000011836020442246169", "0.0000020784710205268875",
          "0.0000003762933050402025", "0.00000006972587465500898",
          "0.000000013157520852673373")
TARGET = ("0.189368266", "-0.0015053", "-0.00008954", "0.00000576")
KAPPA = "1.5283055475426"


def certify(a, b, source_coefficients, target_coefficients, kappa, grid, *, boundary_floor=False):
    """Certify a candidate. Raises ArithmeticError if any check fails."""
    require(0 < Fraction(a) < Fraction(b) < 1, "need 0 < a < b < 1")
    require(isinstance(grid, int) and grid > 0, "need a positive grid size")
    kappa = enclose(kappa)
    require(kappa.lo >= SCALE, "need kappa >= 1")
    step = PI/(2*grid)
    if boundary_floor:
        print("derivative floor mode: --boundary-floor; quarter-grid:", BOUNDARY_GRID)
    source = Cylinder(a, source_coefficients, step, "source", boundary_floor)
    target = Cylinder(b, target_coefficients, step, "target", boundary_floor)
    # G(phi) = D_kappa P(B+i t_b(phi)) - Q(A+i t_a(phi)).
    # G is pi-periodic and G(-phi)=conjugate G(phi); one quadrant suffices.
    sine_step, cosine_step = sine_cosine(2*step)
    sine, cosine = enclose(0), ONE
    max_real = max_speed_squared = 0
    for _ in range(grid+1):
        x, _, dx, dy = source.sample(cosine)
        y, _, du, dv = target.sample(cosine)
        max_real = max(max_real, (kappa*y-x).magnitude())
        max_speed_squared = max(max_speed_squared,
                                (kappa*du-dx).magnitude()**2 + (dv-dy).magnitude()**2)
        sine, cosine = (sine*cosine_step + cosine*sine_step,
                        cosine*cosine_step - sine*sine_step)
    real = at_most(max_real) + kappa*target.value_error + source.value_error
    speed = (at_most(isqrt(max_speed_squared)+1)
             + kappa*target.slope_error + source.slope_error)
    derivative = speed / source.min_speed  # R'(t_a(phi)) = G'(phi)/t'_a(phi)
    transverse = real / source.width
    epsilon = (transverse*transverse + derivative*derivative).sqrt()
    floor = source.slope_floor
    require(epsilon.hi < floor, "residual may destroy injectivity")
    # Norm of derivative of the strip correction is <= epsilon.
    distortion = enclose(Fraction(floor + epsilon.hi, floor - epsilon.hi))
    lower = max(SCALE, (kappa/distortion).lo)
    upper = (kappa*distortion).hi
    print("quarter-grid subintervals:", grid)
    for name, value in (("A", source.width), ("B", target.width)):
        print(f"{name} in [{format_bound(value.lo, False)}, {format_bound(value.hi)}]")
    print("target derivative floor >=", format_bound(target.slope_floor, False))
    print("source derivative floor >=", format_bound(floor, False))
    for name, value in (("sup |Re R|", real), ("sup |G'|", speed),
                        ("sup |R'|", derivative), ("epsilon", epsilon),
                        ("correction distortion", distortion)):
        print(name, "<=", format_bound(value.hi))
    print("cylinder comparison:", format_bound(lower, False),
          "<= K_min <=", format_bound(upper))
    return epsilon, lower, upper


def verify(*, boundary_floor=False):
    epsilon, _, _ = certify("1/4", "1/2", SOURCE, TARGET, KAPPA, GRID,
                            boundary_floor=boundary_floor)
    require(epsilon.hi < SCALE//10**6, "epsilon target missed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--boundary-floor", action="store_true",
                        help="also certify the minimum real derivative via the boundary")
    verify(boundary_floor=parser.parse_args().boundary_floor)
