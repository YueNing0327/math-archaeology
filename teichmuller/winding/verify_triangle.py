"""Certificates for the two transitions of three equal equilateral holes.

Run: python -B verify_triangle.py (Python 3.11+, standard library; keep
verify_winding.py alongside this file). All bounds are rounded outwards.
This computes examples using the analytic remainder and uniqueness proofs;
the numerical checks alone do not establish those proofs.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt

from verify_winding import Interval, PI, log_bounds, require, series, show


def sqrt_bounds(x):
    """Enclose sqrt(x) for a positive rational x."""
    scale = 10**36
    n = isqrt((x * scale**2) // 1)
    return Interval(Q(n, scale), Q(n+1, scale))


ROOT_THREE = sqrt_bounds(Q(3))


def flux_gap(eps, d):
    """Enclose (1+W)A-2B at one rational d in the outer window."""
    require(0 < eps <= Q(1, 10**6) and 0 < d and d**4 <= eps <= (4*d)**4,
            "outside the fourth-root window")
    r = eps/d
    x = log_bounds((1-d*d)/eps)
    y = log_bounds((1+d*d+d**4)/(3*d*d))/2
    a = (x+2*y).widen(9*r*r)
    b = (x-y).widen(6*r*r)

    # W0 = (3/pi) atan(sqrt(3) d / (2-d)). atan is increasing.
    z = ROOT_THREE * (d/(2-d))
    angle = Interval(series(z.lo, True).lo, series(z.hi, True).hi)
    w = (3*angle/PI).widen(6*eps*r)
    return (1+w)*a - 2*b


def locate_outer(eps, digits):
    """Find strict opposite signs, never assigning a sign to an overlap."""
    scale = 10**digits
    # Grid endpoints rounded inwards to stay in [eps**(1/4)/4, eps**(1/4)].
    last = isqrt(isqrt((eps*scale**4) // 1))
    first = last//4 + 1

    @lru_cache(maxsize=None)
    def gap(j):
        return flux_gap(eps, Q(j, scale))

    require(gap(first).lo > 0 and gap(last).hi < 0, "window endpoints")
    # Separate searches: the left certificate uses only positive lower
    # bounds, the right only negative upper bounds. The gap between the
    # searches includes all unresolved midpoints near the zero.
    left, right = first, last
    while right-left > 1:
        mid = (left+right)//2
        if gap(mid).lo > 0:
            left = mid
        else:
            right = mid
    lower = left
    left, right = first, last
    while right-left > 1:
        mid = (left+right)//2
        if gap(mid).hi < 0:
            right = mid
        else:
            left = mid
    upper = right
    require(lower < upper and gap(lower).lo > 0 and gap(upper).hi < 0,
            "missing endpoint signs")
    require(10**7*(upper-lower) < lower, "relative width exceeds target")
    return Interval(Q(lower, scale), Q(upper, scale))


def exponent(eps, d):
    numerator = Interval(-log_bounds(d.hi).hi, -log_bounds(d.lo).lo)
    return numerator/(-log_bounds(eps))


def certify(k):
    eps = Q(1, 10**k)
    digits = min(3*k//2+2, 20)
    outer = locate_outer(eps, digits+k//4)
    inner = sqrt_bounds(eps*(1+eps)**2/(3+eps))
    tau_outer, tau_inner = exponent(eps, outer), exponent(eps, inner)
    require(9*outer.lo**4 > eps and outer.hi**4 < eps,
            "outer transition vs. leading prediction")
    require(Q(1, 4) < tau_outer.lo <= tau_outer.hi < Q(1, 2)
            < tau_inner.lo <= tau_inner.hi < 1, "transition ordering")
    print(f"1e-{k}:")
    print("  d_out  ", show(outer, digits+k//4))
    print("  tau_out", show(tau_outer, digits))
    print("  d_in   ", show(inner, 14+k//2))
    print("  tau_in ", show(tau_inner, 14))


if __name__ == "__main__":
    for power in (6, 8, 12, 16):
        certify(power)
    print("PASS: strict outer endpoint signs and ordered transition brackets.")
