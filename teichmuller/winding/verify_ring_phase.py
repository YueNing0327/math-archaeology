"""Exact finite checks for ring-phase.md (Python 3.11+, standard library).

Run python -B verify_ring_phase.py alongside verify_winding.py. No finite test
of the analytic convergence or ergodic decomposition is claimed.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from math import isqrt

from verify_winding import Interval, PI, log_bounds, require, show


def slit_bound():
    # acosh(29/3) = log((29+8 sqrt(13))/3).
    scale = 10**30
    root = isqrt(13*scale**2)
    lo = log_bounds((29+8*Q(root, scale))/3).lo
    hi = log_bounds((29+8*Q(root+1, scale))/3).hi
    mass = 1+(-log_bounds(Q(5, 3))/Interval(lo, hi))
    require(mass.hi < Q(".827374"), "free family upper bound")
    a, b = Q(1, 4), Q(4)
    c, d = (a+b)/2, (b-a)/2
    require(c/d == Q(17, 15) and (16+c)/d == Q(29, 3), "slit endpoints")
    print("Four-cell family mass at most the constant in", show(mass, 12))


def channel_bounds():
    step = Q(1, 32)
    require((5+step)/16 < PI.lo/8 and 20/PI.lo < 7, "angular clearance")
    require(2*log_bounds(16/PI.lo).hi + log_bounds(2).hi < 4, "inner target")
    require((4+step)/32 + step < Q(3, 16) and Q(4, 32) > step,
            "comparison rectangle")
    require(16*PI.hi + log_bounds(2).hi < 52, "right endpoint")
    require(32**2*(1+Q(1, 16**2)) < 33**2 and
            132**2*(1+Q(1, 32**2)) < 133**2, "midline and gradient")
    print("PASS: logarithmic channel constants.")


def check_finite(signs):
    # Scale the heights by 2*k, and integrate the sign of x-t at cell
    # midpoints independently from the linear height interpolation.
    k = len(signs)
    moment = sum((2*i+1)*s for i, s in enumerate(signs))
    origin = moment-k
    height = origin
    total = 0
    for j, s in enumerate(signs):
        total += height
        require((height+2*j-origin) % (2*k) == 0, "winding compensation")
        midpoint = height+k*s-1
        imaginary = 2*j+1-moment-k*(sum(signs[:j])-sum(signs[j+1:]))
        require(midpoint+imaginary == 0, "boundary log phase")
        height += 2*(k*s-1)
    require(total == 0 and height == origin, "zero mean and closure")


def intrinsic(word):
    """Integer prefix sums; the mean for any shift changes by an integer."""
    prefix = total = 0
    for s in word:
        total += prefix
        prefix += s
    require(prefix == 0, "balanced periodic test")
    return Q(total, len(word)) % 1


def check_blocks(signs):
    pairs = tuple(t for s in signs for t in (s, -s))
    free = tuple(t for s in signs for t in (s, -s, -s, s))
    alpha = Q(signs.count(1), len(signs))
    for word, expected in ((pairs, (alpha-Q(1, 2)) % 1), (free, Q(0))):
        for j in range(len(word)):
            require(intrinsic(word[j:]+word[:j]) == expected, "block phase")
    equal = sum(s == pairs[j-1] for j, s in enumerate(pairs))
    require(Q(equal, len(pairs)) <= min(alpha, 1-alpha), "paired edge count")


def check_flips():
    # exp(2*(G(i-2r)-G(i-2r-1))) is rational. The common factor two
    # in the argument of G cancels in the difference.
    def point(n):
        return max(1, 2*abs(n))

    def dipole(r, i):
        return Q(point(i-2*r), point(i-2*r-1))**2

    require(dipole(0, -1) == Q(1, 4) and dipole(0, 2) == 4,
            "isolated endpoints")
    for r in range(1, 1001):
        require(dipole(r, -1) < 1 and dipole(0, 2*r+2) > 1, "extra flips")
        require(dipole(0, -r)/dipole(0, -r-2) < 1, "left monotonicity")


def main():
    slit_bound()
    channel_bounds()
    count = 0
    for k in range(3, 14, 2):
        for indices in combinations(range(k), k//2):
            signs = [1]*k
            for i in indices:
                signs[i] = -1
            check_finite(signs)
            count += 1
    print("PASS: finite phase and analytic boundary signs,", count, "labeled rings.")
    count = 0
    for n in range(1, 10):
        for signs in product((-1, 1), repeat=n):
            check_blocks(signs)
            count += 1
    print("PASS: every origin in paired and four-cell versions of", count, "block words.")
    check_flips()
    print("PASS: dipole endpoints and sign checks.")


if __name__ == "__main__":
    main()
