"""Exact scalar and wiring checks for seven-logic.md. Python 3.11+, stdlib.

No PDE is solved here. The rank, compactness and small-scale assertions are
analytic results. This checks the numerical margins used in them and the
flux accounting given the satellite rule, not a numerical choice of radii.
"""
from fractions import Fraction as Q
from itertools import product


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def atan_unit_bounds(denominator):
    """Alternating bounds for atan(1/denominator)."""
    x = Q(1, denominator)
    require(0 < x < 1, "arctangent domain")
    lo = sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(8))
    return lo, lo+x**17/17


def exp_bounds(x):
    """Positive Taylor polynomial through degree 64 and a geometric tail."""
    x = Q(x)
    require(0 <= x <= 20, "exponential domain")
    term = total = Q(1)
    for j in range(1, 65):
        term *= x/j
        total += term
    return total, total+term*(x/65)/(1-x/66)


def check_base():
    d, radius = Q(1, 2**10), Q(1, 2**16)
    e5lo, e5hi = exp_bounds(5)
    require(2*d < Q(1, 2) and radius < d/2, "central geometry")
    require(1/(4*d) == 2**8 and d/(2*radius) == 2**5, "collar ratios")
    require(e5hi < 2**8 and e5hi**2 < 2**15, "whole and extra half turns")
    require(1+2*d/radius == 129 < e5lo, "trial norm below 5/2")
    require(exp_bounds(3)[1] < 2**5, "lower norm above 3/4")
    print("PASS: central collars and 3/4 < E0 < 5/2.")


def check_kernel():
    """Bound N=M_s/(pi^2 sinh(1)) on whole closed angular arcs."""
    a, b = atan_unit_bounds(5)
    c, d = atan_unit_bounds(239)
    # Machin's identity pi = 16 atan(1/5) - 4 atan(1/239).
    p, q = Q(314, 100), Q(22, 7)
    require(p < 16*a-4*d <= 16*b-4*c < q, "pi bounds")

    def lower(frac):
        # For |theta|<=frac*pi, just use k=0 and exp(-x)<=1.
        return 2/(exp_bounds(q*q*frac)[1]+3)

    def upper(frac):
        # For |theta|>=frac*pi in [-pi,pi], both exponential tails.
        return 4/exp_bounds(p*p*frac)[0]/(1-1/exp_bounds(2*p*p)[0])

    require(lower(Q(1, 8)) > Q(1, 4), "high sites 0 and pi/8")
    require(upper(Q(1, 2)) < Q(1, 20), "high threshold bound")
    require(lower(Q(9, 10)) > Q(1, 4000), "low threshold bound")
    require(upper(1) < Q(1, 4000), "low site pi")
    require(1/(4*Q(5, 2)) == Q(1, 10) and
            1/(4*Q(3, 4)) == Q(1, 3) < Q(1, 2), "quantile fractions")
    print("PASS: four kernel bounds, including both high sites and the low site.")


def child_flux(parent, angle):
    """Angle in units of pi. The parent argument is the pre-graft flux."""
    require(abs(parent) == Q(1, 2), "expected a selected satellite")
    if angle == 1:
        return -parent
    require(angle in (0, Q(1, 8)), "unknown port")
    return parent


def check_wiring():
    # Only A, B, C take two positions. Each selection uses its own bit.
    angles_a = (Q(1, 4), Q(1, 2))
    angles_b = (-Q(5, 8), -Q(3, 8))
    angles_c = (Q(1, 8), Q(1))
    half = Q(1, 2)
    print("a b c | A B X Y Z C0 C")
    for a, b, c in product(range(2), repeat=3):
        alpha, beta, gamma = angles_a[a], angles_b[b], angles_c[c]
        arc = abs(alpha-beta)
        # Both centers are at radius d, with equal hole radii.
        require(min(arc, 2-arc) >= Q(5, 8), "central separation")
        require(abs(alpha) != abs(beta), "first site on a sign change")
        # The nearer center determines the normal sign at the point 1.
        x_old = half if abs(alpha) < abs(beta) else -half

        y_old = child_flux(x_old, 1)
        z = child_flux(x_old, 0)
        x = x_old-y_old-z
        require(x == x_old, "loading the first stage changed its reading")

        fixed = child_flux(y_old, 0)
        moving = child_flux(y_old, gamma)
        y = y_old-fixed-moving
        require(y+fixed+moving == y_old, "second aggregate")
        require(x+y+z+fixed+moving == x_old, "first aggregate")
        fluxes = (half, -half, x, y, z, fixed, moving)
        require(all(abs(v) == half for v in fluxes), "half turns")
        readings = tuple(int(half-v) for v in fluxes)
        # Check Boolean logic only after the geometry and both grafts.
        want_x = a & b
        want_y = want_x ^ c
        require(readings == (0, 1, want_x, want_y, want_x, 1-want_x, 1-want_y),
                ("wiring", a, b, c, readings))
        require(tuple(int(half+v) for v in fluxes) == tuple(1-n for n in readings),
                "simultaneous complement")
        print(a, b, c, "|", *readings)
    print("PASS: eight input triples and aggregate fluxes.")


if __name__ == "__main__":
    check_base()
    check_kernel()
    check_wiring()
    print("Scalar and wiring checks only; no PDE or radius certification.")
