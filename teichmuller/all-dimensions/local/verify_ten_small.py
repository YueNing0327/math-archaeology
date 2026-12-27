"""Independent directed interval certificate for ten-small.md.

The endpoint payment with A = 11.48 and compression error 1.38*V2
are inputs. Only A0 enters the overlap credit. The proof drops the
positive scaled-row part of D0 and maximizes the logarithmic branch on
all b>0; it does not import another dimension's cover or coefficients.
"""

import argparse
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "finite-threshold"))
from ramp_constants import I, SCALE, interval, log_bounds, power, require


def enclosure(left, right):
    return I(interval(left).lo, interval(right).hi)


EXPONENT = enclosure("6.208", "6.21")
GAMMA = 1 - 1 / EXPONENT
LOG_TWO = log_bounds(interval(2))
DELETION = Q(".173")
OVERLAP = (2 / DELETION) * LOG_TWO
PAYMENT = Q("11.48")
HEIGHT_RATIO = Q(".818")
ROW_SCALE = HEIGHT_RATIO * PAYMENT
ALPHA = Q(".52")
SLOPE = Q(".431")
HORIZONTAL = Q("1.867")
LOSS = Q("5.21")
COMPRESSION_LOSS = Q("1.38")
FIRST_COEFFICIENT = 1 + DELETION + SLOPE * HORIZONTAL + COMPRESSION_LOSS


def verify_constants():
    require(interval(".693").hi < LOG_TWO.lo <= LOG_TWO.hi < interval(".694").lo,
            "log 2")
    require(8 * SCALE < OVERLAP.lo and 9 < ROW_SCALE, "A0 and Lambda")
    require(6 * SCALE < EXPONENT.lo and (EXPONENT - 1).hi <= interval(LOSS).lo,
            "exponent and second layer bound")
    require((1 - GAMMA).lo > interval(".16").hi, "1/p")
    require((1 + DELETION + LOG_TWO).hi < interval(HORIZONTAL).lo, "horizontal derivative")
    require((4 * SLOPE * LOG_TWO).hi < interval(1 + SLOPE).lo, "concavity")

    # z <= 1/2 gives Z <= 1/64.
    require(Q(".16") / (2 * Q(65, 64)**2) > Q(1, 13), "a/Z")
    require(1 / (1 + Q(1, 64 * 9**6)) > Q(".999"), "r_Lambda")
    require(ALPHA * PAYMENT * Q(".999") - 1 > Q("4.96"), "sZ")
    require(ALPHA / HEIGHT_RATIO * Q(65, 64) / 9**5 < Q(".0001"), "h2")
    require(FIRST_COEFFICIENT + LOSS * Q(".0001") < Q("3.36"), "J")
    require(2 * (1 + SLOPE) == Q("2.862"), "w")
    require(2**2 < 26 * 64 < 2**11 and 11 * LOG_TWO.hi < 8 * SCALE, "log 1664")
    require((Q("3.36") + Q("2.862") * 8) / 64 < Q("4.96"), "tail")
    print("0 < z <= 1/2: PASS; a>Z/13, sZ>4.96, h2<.0001, J<3.36, w<2.862")


def margin(left, right):
    z = enclosure(left, right)
    argument = power(z, EXPONENT)
    normalizer = power(1 + 1 / argument, GAMMA)
    r_scaled = power(1 + power(z / ROW_SCALE, EXPONENT), -GAMMA)
    s = ALPHA * PAYMENT * r_scaled * normalizer / z - 1 / argument
    h2_upper = (ALPHA / HEIGHT_RATIO) * normalizer * power(z / ROW_SCALE, EXPONENT - 1)
    # h is decreasing in Z and increasing in gamma; use its upper bound.
    x, g = argument.low(), GAMMA.high()
    h_upper = ((power(1 + x, g) - 1) / (g * x)).high()
    charge = FIRST_COEFFICIENT * h_upper + LOSS * h2_upper

    # Replace a and D0 by lower bounds before taking the maximum in b.
    a = 1 - h_upper
    projection = ((1 - ALPHA) * normalizer).low()
    u = 1 + a
    w = (1 + SLOPE) * u
    difference = w - 2 * a
    require(min(a.lo, h_upper.lo, projection.lo, difference.lo) > 0,
            f"domain in [{left},{right}]")
    first = w * log_bounds(u / a) - a * OVERLAP
    last = w * log_bounds(u / (a + projection))
    # For all b>0, the logarithmic branch has its maximum at
    # b=2*a^2/(D*(w-2*a)), where a+D*b=a*w/(w-2*a).
    peak = (w * log_bounds(u * difference / (a * w))
            + 2 * a * log_bounds(2 * a * a / (projection * difference)))
    return s.lo - charge.hi - max(0, first.hi, last.hi, peak.hi)


def verify_cover(refine):
    count = 155 * 2**refine
    step = (Q(41, 20) - Q(1, 2)) / count
    edges = [Q(1, 2) + j * step for j in range(count + 1)]
    require(edges[0] == Q(1, 2) and edges[-1] == Q(41, 20), "coverage")
    worst = min(margin(left, right) for left, right in zip(edges, edges[1:]))
    require(worst > 0, f"uncertified minimum {worst}/{SCALE}")
    digits = 10**14
    whole, fraction = divmod(worst * digits // SCALE, digits)
    print("p in [6.208,6.21], z in [1/2,41/20]:", count, "closed boxes;",
          "minimum gap >=", f"{whole}.{fraction:014d}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=[0, 1, 2], default=0)
    options = parser.parse_args()
    verify_constants()
    verify_cover(options.refine)
