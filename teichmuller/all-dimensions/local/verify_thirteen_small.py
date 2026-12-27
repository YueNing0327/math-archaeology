"""小 z 标量证书：5.78 <= p <= 5.87，0 < z <= 43/20。

沿用 lower-small.md (2)–(5)，其中 (2) 由变曲率证明另给，本脚本不认证超模性。
取 d=.173、A0=2 log(2)/d，M=.301，K<=1.867，J=h*(1+d+M*K)+4.87*h2。
第二层按高 v/eta、行 w_(eta*A0)，eta=.91、alpha=.47；以原 v 写 V2、T2
时沿用 verify_fifteen_small.py 的换算，原交叠界仍用 A0 而非 eta*A0。
"""

import argparse
from fractions import Fraction as Q

from verify_fifteen_small import (LOG_TWO, SCALE, enclosure, interval, require,
                                  verify_slabs)


EXPONENT_EDGES = ("5.78", "5.80", "5.82", "5.84", "5.86", "5.87")
DELETION = Q(".173")
HORIZONTAL = Q("1.867")
SLOPE = Q(".301")
ALPHA = Q(".47")
HEIGHT_RATIO = Q(".91")
LOSS = Q("4.87")


def verify_constants():
    exponent = enclosure(EXPONENT_EDGES[0], EXPONENT_EDGES[-1])
    gamma = 1 - 1 / exponent
    stretch = (2 / DELETION) * LOG_TWO
    require(interval(".693").hi < LOG_TWO.lo <= LOG_TWO.hi < interval(".694").lo,
            "log 2")
    require(8 * SCALE < stretch.lo and 7 * SCALE < (HEIGHT_RATIO * stretch).lo,
            "A0 > 8 and B = eta*A0 > 7")
    require(5 * SCALE < exponent.lo and (exponent - 1).hi <= interval(LOSS).lo,
            "exponent and second layer bound")
    require(interval(".8").hi < gamma.lo <= gamma.hi < interval(".83").lo,
            "gamma")
    require((1 + DELETION + LOG_TWO).hi < interval(HORIZONTAL).lo,
            "horizontal derivative")
    require((4 * SLOPE * LOG_TWO).hi < interval(1 + SLOPE).lo, "concavity")

    # For z <= 1/2 we have Z <= 1/32. As in lower-small.md section 4,
    # a > Z/13 and r_B > .999. Here h2 <= (alpha/eta)*B^(1-p)*(1+Z)^gamma.
    require(Q(".17") / (2 * Q(33, 32)**2) > Q(1, 13), "a/Z")
    require(1 / (1 + Q(1, 32 * 7**5)) > Q(".999"), "r_B")
    require(ALPHA * 8 * Q(".999") - 1 > Q("2.75"), "sZ")
    require(ALPHA / HEIGHT_RATIO * Q(33, 32) / 7**4 < Q(".001"), "h2")
    require(1 + DELETION + SLOPE * HORIZONTAL + LOSS * Q(".001") < Q("1.74"), "J")
    require(2 * (1 + SLOPE) == Q("2.602"), "w")
    # Z*(1.74+2.602*log(26/Z)) increases; at Z=1/32 use 1 < log 832 < 7.
    require(2**2 < 26 * 32 < 2**10 and 10 * LOG_TWO.hi < 7 * SCALE, "log 832")
    require((Q("1.74") + Q("2.602") * 7) / 32 < Q("2.75"), "tail")
    print("0 < z <= 1/2: PASS; a>Z/13, sZ>2.75, h2<.001, J<1.74, w<2.602")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=[0, 1, 2], default=0)
    options = parser.parse_args()
    verify_constants()
    verify_slabs(options.refine, endpoint=Q(43, 20), exponent_edges=EXPONENT_EDGES,
                 height_ratio=HEIGHT_RATIO, alpha=ALPHA, slope=SLOPE, loss=LOSS,
                 d=DELETION, horizontal=HORIZONTAL)
