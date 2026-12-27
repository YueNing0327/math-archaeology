"""Directed interval certificate for lower-small.md. Run with Python 3.10+.

Only the integer interval arithmetic is imported. Two closed p-intervals
are checked on each z-interval; no sampled exponents enter the proof.
"""

import argparse
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "finite-threshold"))
from ramp_constants import I, SCALE, interval, log_bounds, power, require


def enclosure(left, right):
    return I(interval(left).lo, interval(right).hi)


EXPONENT_EDGES = ("5.0749", "5.35", "5.63")
LOG_TWO = log_bounds(interval(2))
STRETCH = 12 * LOG_TWO
ALPHA = Q(".42")
SLOPE = Q(".213")
CURVATURE = Q(".115")
BASE = 1 + Q(1, 6)
HORIZONTAL = BASE + LOG_TWO
LOSS = Q("4.63")


def verify_constants():
    require(interval(".69").hi < LOG_TWO.lo <= LOG_TWO.hi < interval(".70").lo,
            "log 2")
    require(8 * SCALE < STRETCH.lo <= STRETCH.hi < 9 * SCALE, "stretch")
    exponent = enclosure(EXPONENT_EDGES[0], EXPONENT_EDGES[-1])
    gamma = 1 - 1 / exponent
    require(interval(".8").hi < gamma.lo <= gamma.hi < interval(".83").lo,
            "gamma")
    require((exponent - 1).hi <= interval(LOSS).lo, "second layer")
    limit = Q("1.86")
    require(HORIZONTAL.hi < interval(limit).lo, "horizontal derivative")
    remainder = 1 - SLOPE * (2 * limit - 1) - CURVATURE * limit**2
    require(remainder == Q(".022786"), "mixed derivative")
    require((4 * SLOPE * LOG_TWO).hi < interval(1 + SLOPE).lo, "concavity")
    # Z = z**p <= 1/32 in this tail.
    require(Q(".17") / (2 * Q(33, 32)**2) > Q(1, 13), "a/Z")
    require(1 / (1 + Q(1, 32 * 8**5)) > Q(".999"), "r_A")
    require(ALPHA * 8 * Q(".999") - 1 > 2, "sZ")
    require(ALPHA * Q(33, 32) / 8**4 < Q(".001"), "h2")
    require(BASE + SLOPE * limit + LOSS * Q(".001") < Q("1.57"), "J")
    require(2 * (1 + SLOPE) == Q("2.426"), "w")
    require(2**2 < 26 * 32 < 2**10, "log 832")
    require((Q("1.57") + Q("2.426") * 7) / 32 < 2, "tail")
    print("Constants and 0 < z <= 1/2: PASS; mixed derivative factor >", remainder)


def slab(left, right, exponent):
    z = enclosure(left, right)
    gamma = 1 - 1 / exponent
    argument = power(z, exponent)
    normalizer = power(1 + 1 / argument, gamma)
    r_one = power(1 + argument, -gamma)
    r_stretch = power(1 + power(z / STRETCH, exponent), -gamma)
    s = (ALPHA * STRETCH * r_stretch - r_one) * normalizer / z
    h2_bound = ALPHA * normalizer * power(z / STRETCH, exponent - 1)
    # h is decreasing in Z and increasing in gamma. Only its upper bound
    # enters: (1+a) log((1+a)/(a+Db)) is nonincreasing in a = 1-h.
    x, g = argument.low(), gamma.high()
    h_upper = ((power(1 + x, g) - 1) / (g * x)).high()
    charge = h_upper * (BASE + SLOPE * HORIZONTAL) + LOSS * h2_bound
    a = 1 - h_upper
    projection = ((1 - ALPHA) * normalizer).low()
    u = 1 + a
    w = (1 + SLOPE) * u
    require(min(h_upper.lo, a.lo, projection.lo, (w - 2 * a).lo) > 0,
            f"domain in [{left},{right}]")

    def log_term(b):
        return w * log_bounds(u / (a + projection * b))

    affine = max((log_term(0) - a * STRETCH).hi, log_term(1).hi)
    stationary = 2 * a * a / (projection * (w - 2 * a))
    b = I(min(SCALE, stationary.lo), min(SCALE, stationary.hi))
    logarithmic = (log_term(b) + 2 * a * log_bounds(b)).hi
    return s.lo - charge.hi - max(0, affine, logarithmic)


def verify_slabs(refine):
    exponents = [enclosure(a, b) for a, b in zip(EXPONENT_EDGES, EXPONENT_EDGES[1:])]
    pending = [(Q(1, 2), Q(12, 5), 0, refine)]
    gaps = []
    max_depth = 0
    while pending:
        left, right, depth, extra = pending.pop()
        gap = min(slab(left, right, exponent) for exponent in exponents)
        certified = gap > SCALE // 100
        if certified and extra == 0:
            gaps.append(gap)
            max_depth = max(max_depth, depth)
            continue
        require(depth < 20, f"unverified slab [{left}, {right}]")
        middle = (left + right) / 2
        extra -= int(certified)
        pending.extend([(left, middle, depth + 1, extra),
                        (middle, right, depth + 1, extra)])
    digits = 10**14
    whole, fraction = divmod(min(gaps) * digits // SCALE, digits)
    print("p in [5.0749,5.63], z in [1/2,12/5]:", len(gaps), "closed z slabs;",
          len(gaps) * len(exponents), "closed boxes;",
          "max depth", max_depth, "minimum gap >=",
          f"{whole}.{fraction:014d}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=[0, 1, 2], default=0)
    options = parser.parse_args()
    verify_constants()
    verify_slabs(options.refine)
