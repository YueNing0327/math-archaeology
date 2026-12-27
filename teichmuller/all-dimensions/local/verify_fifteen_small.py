"""独立区间证书：5.67 <= p <= 5.73，0 < z <= 12/5。

沿用 lower-small.md (1)–(5)，取 alpha=.43, M=.249, kappa=.093, J 中
4.63 改 4.73；第二层以高 v/tau、行 w_B 计，tau=.92、B=tau*A0，
故仍按 v 写 V2、T2 时系数为 h2=alpha*A0*(1-r_B)/(gamma*q)、
s=(alpha*A0*r_B-r_1)/q、D0=(1-alpha)*W+alpha*((1+1/Z)/(1+(B/z)^p))^gamma，
其中 W=(1+1/Z)^gamma；原交叠界 C_b 仍用 A0。
"""

import argparse
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "finite-threshold"))
from ramp_constants import I, SCALE, interval, log_bounds, power, require


def enclosure(left, right):
    return I(interval(left).lo, interval(right).hi)


EXPONENT = enclosure("5.67", "5.73")
GAMMA = 1 - 1 / EXPONENT
LOG_TWO = log_bounds(interval(2))
STRETCH = 12 * LOG_TWO
HEIGHT_RATIO = Q(".92")
ROW_SCALE = HEIGHT_RATIO * STRETCH
ALPHA = Q(".43")
SLOPE = Q(".249")
CURVATURE = Q(".093")
BASE = 1 + Q(1, 6)
HORIZONTAL = BASE + LOG_TWO
LOSS = Q("4.73")


def verify_constants():
    require(interval(".69").hi < LOG_TWO.lo <= LOG_TWO.hi < interval(".70").lo,
            "log 2")
    require(8 * SCALE < STRETCH.lo and 7 * SCALE < ROW_SCALE.lo, "A0 and B")
    require(interval(".8").hi < GAMMA.lo <= GAMMA.hi < interval(".83").lo,
            "gamma")
    require(5 * SCALE < EXPONENT.lo and (EXPONENT - 1).hi <= interval(LOSS).lo,
            "exponent and second layer bound")
    limit = Q("1.86")
    require(HORIZONTAL.hi < interval(limit).lo, "horizontal derivative")
    remainder = 1 - SLOPE * (2 * limit - 1) - CURVATURE * limit**2
    require(remainder == Q(".0009772"), "mixed derivative")
    require((4 * SLOPE * LOG_TWO).hi < interval(1 + SLOPE).lo, "concavity")
    # For z <= 1/2, Z <= 1/32.  As in lower-small.md section 4,
    # a > Z/13, r_B > .999 and s > 2/Z.  Now
    # h2 <= (alpha/tau) * B^(1-p) * (1+Z)^gamma, since 1-r_B <= gamma*Z/B^p.
    require(Q(".17") / (2 * Q(33, 32)**2) > Q(1, 13), "a/Z")
    require(1 / (1 + Q(1, 32 * 7**5)) > Q(".999"), "r_B")
    require(ALPHA * 8 * Q(".999") - 1 > 2, "sZ")
    require(ALPHA / HEIGHT_RATIO * Q(33, 32) / 7**4 < Q(".001"), "h2")
    require(BASE + SLOPE * limit + LOSS * Q(".001") < Q("1.64"), "J")
    require(2 * (1 + SLOPE) == Q("2.498"), "w")
    # Z * (1.64 + 2.498*log(26/Z)) increases to its right endpoint.
    require(2**2 < 26 * 32 < 2**10, "log 832")
    require((Q("1.64") + Q("2.498") * 7) / 32 < 2, "tail")
    print("Constants and 0 < z <= 1/2: PASS; mixed derivative factor > 0.0009772")


def slab(left, right, *, exponent=EXPONENT, height_ratio=HEIGHT_RATIO,
         alpha=ALPHA, slope=SLOPE, loss=LOSS, d=Q(1, 6), horizontal=HORIZONTAL,
         compression_loss=Q(0)):
    """Return a lower bound for (5), in units of 1/SCALE."""
    z = enclosure(left, right)
    gamma = 1 - 1 / exponent
    stretch = (2 / d) * LOG_TWO
    row_scale = height_ratio * stretch
    argument = power(z, exponent)
    normalizer = power(1 + 1 / argument, gamma)
    q = z / normalizer
    r_one = power(1 + argument, -gamma)
    r_scaled = power(1 + power(z / row_scale, exponent), -gamma)
    s = (alpha * stretch * r_scaled - r_one) / q
    h2 = alpha * stretch * (1 - r_scaled) / (gamma * q)
    projection = ((1 - alpha) * normalizer
                  + alpha * power((1 + 1 / argument)
                                  / (1 + power(row_scale / z, exponent)), gamma))
    # h is decreasing in Z and increasing in gamma. Only its upper bound
    # enters: (1+a) log((1+a)/(a+Db)) is nonincreasing in a = 1-h.
    x, g = argument.low(), gamma.high()
    h_upper = ((power(1 + x, g) - 1) / (g * x)).high()
    charge = h_upper * (1 + d + slope * horizontal + compression_loss) + loss * h2
    a = 1 - h_upper
    d0 = projection.low()
    u = 1 + a
    w = (1 + slope) * u
    require(min(h_upper.lo, h2.lo, a.lo, d0.lo, (w - 2 * a).lo) > 0,
            f"domain in [{left},{right}]")

    def log_term(b):
        return w * log_bounds(u / (a + d0 * b))

    affine = max((log_term(0) - a * stretch).hi, log_term(1).hi)
    stationary = 2 * a * a / (d0 * (w - 2 * a))
    b = I(min(SCALE, stationary.lo), min(SCALE, stationary.hi))
    logarithmic = (log_term(b) + 2 * a * log_bounds(b)).hi
    return s.lo - charge.hi - max(0, affine, logarithmic)


def verify_slabs(refine, *, endpoint=Q(12, 5), exponent_edges=("5.67", "5.73"),
                 **parameters):
    exponents = [enclosure(a, b) for a, b in zip(exponent_edges, exponent_edges[1:])]
    pending = [(Q(1, 2), endpoint, 0, refine)]
    gaps = []
    max_depth = 0
    while pending:
        left, right, depth, extra = pending.pop()
        gap = min(slab(left, right, exponent=p, **parameters) for p in exponents)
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
    print(f"p in [{exponent_edges[0]},{exponent_edges[-1]}], z in [1/2,{endpoint}]:",
          len(gaps) * len(exponents), "closed boxes;",
          "max depth", max_depth, "minimum gap >=",
          f"{whole}.{fraction:014d}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=[0, 1, 2], default=0)
    options = parser.parse_args()
    verify_constants()
    verify_slabs(options.refine)
