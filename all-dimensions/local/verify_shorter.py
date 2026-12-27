"""Small-z two-layer certificate and an independent finite supermodularity check.

Usage: python -B verify_shorter.py [--refine 1]
Only the directed integer interval arithmetic is imported from ramp_constants.
In particular, the old exponent interval and its precomputed values are not used.
"""

import argparse
from fractions import Fraction as Q
from math import exp, expm1, log, log1p
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "finite-threshold"))
from ramp_constants import (I, SCALE, exp_point, interval, log_bounds, power,
                            require)


def enclosure(left, right):
    return I(interval(left).lo, interval(right).hi)


def minimum(first, second):
    first, second = interval(first), interval(second)
    return I(min(first.lo, second.lo), min(first.hi, second.hi))


def positive(value):
    return -minimum(-value, 0)


def exponential(value):
    return I(exp_point(value.lo).lo, exp_point(value.hi).hi)


def lower_string(raw):
    whole, decimals = divmod(raw * 10**14 // SCALE, 10**14)
    return f"{whole}.{decimals:014d}"


DIMENSION = 303
EXPONENT = enclosure("5.074", "5.1")
GAMMA = 1 - 1 / EXPONENT
LOG_TWO = log_bounds(interval(2))
STRETCH = 12 * LOG_TWO
ALPHA = interval(Q(7, 20))
BASE_ERROR = interval(".06")
LOG_ERROR = interval(".034")


def verify_constants_and_tail():
    require(LOG_TWO.lo > interval(".69").hi and LOG_TWO.hi < interval(".70").lo,
            "log 2")
    require(GAMMA.lo > interval(".8").hi and GAMMA.hi < interval(".81").lo,
            "gamma")
    require(8 * SCALE < STRETCH.lo < STRETCH.hi < 9 * SCALE, "stretch")
    require(4 * 2**2 + 6 * 3 < DIMENSION, "mixed partial")
    require((23 * LOG_TWO + 1).hi < 18 * SCALE, "deletion constant")
    require(18 * SCALE < DIMENSION * BASE_ERROR.lo, "constant error")
    require(10 * SCALE < DIMENSION * LOG_ERROR.lo, "log error")
    alpha = Q(7, 20)
    require(Q(".19") / (2 * Q(33, 32)**2) > Q(1, 12), "a/Z")
    require(1 / (1 + Q(1, 32 * 8**5)) > Q(".999"), "r_A")
    require(alpha * 8 * Q(".999") - 1 > Q("1.7"), "sZ")
    require(alpha * Q(33, 32) / 8**4 < Q(".001"), "h2")
    require(Q(7, 6) + Q("4.1") * Q(".001") + Q(".06") < Q("1.24"), "J")
    require(2 + Q(".034") < Q("2.04") and 12 * Q("2.04") < 25, "U")
    require(800 < 2**10 and 10 * LOG_TWO.hi < 7 * SCALE, "log 800")
    require((Q("1.24") + Q("2.04") * 7) / 32 < Q("1.7"), "tail")
    print("Analytic constants and 0 < z <= 1/2: PASS")


def h_value(argument, gamma):
    return (power(1 + argument, gamma) - 1) / (gamma * argument)


def slab(left, right):
    z = enclosure(left, right)
    argument = power(z, EXPONENT)
    normalizer = power(1 + 1 / argument, GAMMA)
    q = z / normalizer
    r_one = power(1 + argument, -GAMMA)
    r_stretched = power(1 + power(z / STRETCH, EXPONENT), -GAMMA)
    # The secant slope h is decreasing in Z and increasing in gamma.
    h = I(h_value(argument.high(), GAMMA.low()).lo,
          h_value(argument.low(), GAMMA.high()).hi)
    h2 = ALPHA * STRETCH * (1 - r_stretched) / (GAMMA * q)
    s = (ALPHA * STRETCH * r_stretched - r_one) / q
    a = (1 - h).low()
    # Drop the positive r_stretched term of 1-k, not a prepaid gamma*h2.
    projection = ((1 - ALPHA) * normalizer).low()
    upper = (2 - h + LOG_ERROR).high()
    charge = Q(7, 6) * h + Q(41, 10) * h2 + BASE_ERROR
    if min(a.lo, h.lo, h2.lo, s.lo, projection.lo, (upper - 2 * a).lo) <= 0:
        return None

    def log_term(b):
        return upper * log_bounds(upper / (a + projection * b))

    # C_b = min{A0(1-b), -2 log b}; the first branch is convex.
    affine_branch = max((log_term(0) - a * STRETCH).hi, log_term(1).hi)
    # The derivative of the second branch has a linear numerator.
    critical = 2 * a * a / (projection * (upper - 2 * a))
    b = minimum(1, critical)
    log_branch = (log_term(b) + 2 * a * log_bounds(b)).hi
    gap = s.lo - charge.hi - max(0, affine_branch, log_branch)
    return gap if gap > 0 else None


def verify_slabs(refine):
    stack = [(Q(1, 2), Q(27, 10), 0, refine)]
    margins = []
    maximum_depth = 0
    while stack:
        left, right, depth, extra = stack.pop()
        margin = slab(left, right)
        if margin is not None and not extra:
            margins.append(margin)
            maximum_depth = max(maximum_depth, depth)
            continue
        require(depth < 24, f"unverified z slab [{left}, {right}]")
        middle = (left + right) / 2
        extra -= int(margin is not None)
        stack.extend([(left, middle, depth + 1, extra),
                      (middle, right, depth + 1, extra)])
    print("p in [5.074,5.1], z in [1/2,27/10]:",
          len(margins), "closed slabs, max depth", maximum_depth,
          "minimum certified margin", lower_string(min(margins)))


def price(u):
    """Evaluate the actual, uncapped A and the minimum defining B."""
    cutoff = interval(Q(4, DIMENSION))
    x = minimum(positive(u), cutoff)
    slope = exponential(x) - 1
    positive_charge = slope - x + slope * positive(u - cutoff)
    y = positive(-u - 1)
    t = minimum(positive(-u), Q(39, 10)) / (DIMENSION - 1)
    negative_charge = minimum((2 * y * y) / DIMENSION,
                              (DIMENSION - 1) * (exponential(t) - 1 - t))
    return 1 + u + positive_charge - negative_charge


def verify_finite_lattice():
    """Enumerate elementary lattice squares, independently of the Hessian."""
    # Each pattern gives the fixed logarithms of the vertical denominators.
    labels = [
        [Q(index - 2, 2) for index in range(8)],
        [Q(4 - index, 2) for index in range(8)],
        [Q(value, 1000) for value in (0, -13, -14, 1000, 2010, 2300, 3900, 3901)],
    ]
    widths = [Q(value, 16) for value in (1, 2, 1, 3, 2, 3, 3, 1)]
    require(sum(widths) == 1, "test widths")
    size = len(widths)
    count = 0
    lowest = None
    for offsets in labels:
        charges = [interval(0)]
        for mask in range(1, 1 << size):
            occupied = [widths[j] if (mask >> j) & 1 else Q(0) for j in range(size)]
            length = sum(occupied)
            penalty = LOG_TWO * length
            for end in range(1, size + 1):
                inside = sum(occupied[:end])
                holes = sum(widths[:end]) - inside
                penalty = minimum(penalty, LOG_TWO * (length - inside) + holes / 6)
            log_length = log_bounds(interval(length)) - penalty / length
            charges.append(sum(amount * price(log_length - offsets[j])
                               for j, amount in enumerate(occupied) if amount))
        for first in range(size):
            for second in range(first):
                a, b = 1 << first, 1 << second
                for mask in range(1 << size):
                    if mask & (a | b):
                        continue
                    difference = (charges[mask | a | b] + charges[mask]
                                  - charges[mask | a] - charges[mask | b])
                    require(difference.lo > 0, f"lattice failure: {mask}, {first}, {second}")
                    count += 1
                    lowest = difference.lo if lowest is None else min(lowest, difference.lo)
    require(count == 5376, "lattice count")
    print("Finite cross-check only:", count, "elementary squares, minimum margin",
          lower_string(lowest))


def probe_full_budget():
    """Floating-point end-to-end check of (1), without using any scalar bounds."""
    m, c, d, alpha = DIMENSION, log(2), 1/6, .35
    stretch = 2*c/d

    def fee(line, step):
        return step * min(c*sum(line[k:]) + d*(k-sum(line[:k]))
                          for k in range(len(line)+1))

    def rate(u):
        if u >= 0:
            x = min(u, 4/m)
            return 1 + u + expm1(x) - x + expm1(x)*(u-x)
        t = min(-u, 3.9)/(m-1)
        return 1 + u - min(2*max(-u-1, 0)**2/m, (m-1)*(expm1(t)-t))

    def charge(layers, lengths, dy):
        total = 0
        for row, height in layers:
            width = sum(row)*dy
            if width:
                horizontal = log(width) - fee(row, dy)/width
                total += dy * height * sum(rate(horizontal-log(length))
                                          for active, length in zip(row, lengths) if active)
        return total

    def layers(heights):
        ends = sorted(set([0]+heights))
        return [([value >= top for value in heights], top-bottom)
                for bottom, top in zip(ends, ends[1:])]

    def coefficients(p, z):
        gamma = 1-1/p
        argument = z**p
        log_r = -gamma*log1p(argument)
        log_ra = -gamma*log1p(argument/stretch**p)
        q = argument*exp(log_r)
        h = -expm1(log_r)/(gamma*q)
        h2 = -alpha*stretch*expm1(log_ra)/(gamma*q)
        k = 1-((1-alpha)*z + alpha*stretch*(argument/stretch**p)*exp(log_ra))/q
        s = (alpha*stretch*exp(log_ra)-exp(log_r))/q
        return h, h2, k, s

    probes = [(p, [coefficients(p, z) for z in (.07, .5, .9, 1.55, 2, 2.35, 2.7)])
              for p in (5.074, 5.087, 5.1)]
    count = 0
    smallest_bad = float("inf")
    for mask in range(1, 1 << 12):
        columns = [[(mask >> (x+4*y)) & 1 for x in range(4)] for y in range(3)]
        dy = 1/sum(any(column) for column in columns)
        for ratio in (.49, .991, 1, 1.49, 2):
            dx = ratio*dy
            lengths = [sum(column)*dx for column in columns]
            v = [fee(column, dx)/(2*c) for column in columns]
            b = dy*sum(value > 0 for value in v)
            volume = dy*sum(v)
            modified = [size*exp(-2*c*value/size) if size else 0
                        for size, value in zip(lengths, v)]
            first = [size-value for size, value in zip(lengths, v)]
            original_price = charge(((row, dx) for row in zip(*columns)), modified, dy)
            first_price = charge(layers(first), first, dy)
            second = layers(v)
            for p, parameters in probes:
                # Empty second layer gives an empty sum. Otherwise 0 <= r <= 1.
                missing = [(1-sum(row)*dy/b, height) for row, height in second]
                loss = b*(1-1/p)*sum(height*r*(1-r**p) for r, height in missing)
                for h, h2, k, s in parameters:
                    balance = (1+b*b-original_price-h*(1-first_price)
                               -h2*loss-k*b*b+s*volume)
                    require(balance >= -2e-13, f"budget failed: {mask}, {p}, {ratio}")
                    if b:
                        smallest_bad = min(smallest_bad, balance)
                    count += 1
    require(count == 429975, "probe count")
    print("Floating-point probes only:", count, "budgets, minimum with b>0", smallest_bad)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=[0, 1, 2], default=0)
    options = parser.parse_args()
    verify_constants_and_tail()
    verify_slabs(options.refine)
    verify_finite_lattice()
    probe_full_budget()


if __name__ == "__main__":
    main()
