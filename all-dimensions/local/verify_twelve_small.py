"""Directed interval certificate for twelve-small.md.

The compression estimate with error V2/2 is an input, not tested here.
The common cover routine sees this allowance only in the coefficient of h.
"""

import argparse
from fractions import Fraction as Q

from verify_fifteen_small import (LOG_TWO, SCALE, enclosure, interval, require,
                                  verify_slabs)


EXPONENT_EDGES = ("5.94", "6")
DELETION = Q(1, 6)
HORIZONTAL = Q("1.86")
SLOPE = Q(".334")
ALPHA = Q(".57")
HEIGHT_RATIO = Q(".87")
LOSS = Q(5)
COMPRESSION_LOSS = Q(1, 2)


def verify_constants():
    exponent = enclosure(*EXPONENT_EDGES)
    stretch = (2 / DELETION) * LOG_TWO
    require(interval(".693").hi < LOG_TWO.lo <= LOG_TWO.hi < interval(".694").lo,
            "log 2")
    require(8 * SCALE < stretch.lo and 7 * SCALE < (HEIGHT_RATIO * stretch).lo,
            "A0 > 8 and B = eta*A0 > 7")
    # Check p <= 6 directly so 1-gamma >= 1/6 includes the upper endpoint.
    require(5 * SCALE < exponent.lo <= exponent.hi <= 6 * SCALE,
            "1-gamma >= 1/6")
    require((exponent - 1).hi <= interval(LOSS).lo, "second layer bound")
    require((1 + DELETION + LOG_TWO).hi < interval(HORIZONTAL).lo,
            "horizontal derivative")
    require((4 * SLOPE * LOG_TWO).hi < interval(1 + SLOPE).lo, "concavity")

    # 0 < z <= 1/2: Z <= 1/32. The previous a > Z/13 still holds.
    require(1 / (12 * Q(33, 32)**2) > Q(1, 13), "a/Z")
    require(1 / (1 + Q(1, 32 * 7**5)) > Q(".999"), "r_B")
    require(ALPHA * 8 * Q(".999") - 1 > Q("3.55"), "sZ")
    require(ALPHA / HEIGHT_RATIO * Q(33, 32) / 7**4 < Q(".001"), "h2")
    require(1 + DELETION + SLOPE * HORIZONTAL + COMPRESSION_LOSS
            + LOSS * Q(".001") < Q("2.30"), "J")
    require(2 * (1 + SLOPE) == Q("2.668"), "w")
    # Z*(2.30+2.668*log(26/Z)) increases; at Z=1/32 use 1 < log 832 < 7.
    require(2**2 < 26 * 32 < 2**10 and 10 * LOG_TWO.hi < 7 * SCALE, "log 832")
    require((Q("2.30") + Q("2.668") * 7) / 32 < Q("3.55"), "tail")
    print("0 < z <= 1/2: PASS; a>Z/13, sZ>3.55, h2<.001, J<2.30, w<2.668")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=[0, 1, 2], default=0)
    options = parser.parse_args()
    verify_constants()
    verify_slabs(options.refine, endpoint=Q(2), exponent_edges=EXPONENT_EDGES,
                 height_ratio=HEIGHT_RATIO, alpha=ALPHA, slope=SLOPE, loss=LOSS,
                 d=DELETION, horizontal=HORIZONTAL, compression_loss=COMPRESSION_LOSS)
