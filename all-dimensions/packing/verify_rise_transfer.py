"""Sharp one-column angle remainder in rise-transfer.md.

The endpoint test plus the analytic sign pattern proves the sharp bracket.
A separate subdivision verifies the convenient rounded coefficient .499.
All comparisons use rational arithmetic, without a floating-point search.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache

from verify_rise import P, neglog_lo
from verify_rise_next import PAY
from ramp_constants import SCALE, interval, log_bounds, power, require


RESERVE = 1 - PAY
GAMMA = 1 - 1 / P
LEFT = Q(".20016715182704974")
RIGHT = Q(".20016715182704975")
LOWER = Q(".49868306572662990996")
UPPER = Q(".49868306572662990997")
PRICE = Q(".498683065727")


def value_and_derivatives(v):
    """Return F(v), F'(v), and v*F''(v), with outward rounding."""
    x = interval(v)
    xp = power(1 - x, interval(P))
    log_x = log_bounds(x)
    f = (1 - x) * GAMMA * (1 - xp) + RESERVE * x * log_x
    df = GAMMA * ((P + 1) * xp - 1) + RESERVE * (1 + log_x)
    vddf = RESERVE - (P ** 2 - 1) * x * xp / (1 - x)
    return f, df, vddf


def peak():
    require(P == Q("9.411") and RESERVE == Q(".4"), "upstream constants")
    require(0 < 1 / P < LEFT < RIGHT < 1, "peak interval")
    require(RESERVE < LOWER < UPPER < PRICE < Q(".499"), "rounded price")
    f, left_slope, _ = value_and_derivatives(LEFT)
    _, right_slope, right_curvature = value_and_derivatives(RIGHT)
    require(left_slope.lo > 0 > right_slope.hi, "bracket the critical point")
    # v*F'' increases to the right of 1/P. The left tangent is an upper bound.
    require(right_curvature.hi < 0, "concavity throughout the bracket")
    upper = f + (RIGHT - LEFT) * left_slope
    require(f.lo > interval(LOWER).hi, "peak lower bound")
    require(upper.hi < interval(UPPER).lo, "peak upper bound")
    print("PASS: sharp one-column coefficient in "
          "(.49868306572662990996, .49868306572662990997)")


@lru_cache(None)
def omega_hi(v):
    if v == 1:
        return GAMMA
    return GAMMA * (1 - Q(power(interval(1 - v), interval(P)).lo, SCALE))


def entropy_lo(v):
    return v * neglog_lo(v) if v else Q(0)


def rounded(refine):
    """Cross-check on all of [0,1], without locating any stationary point."""
    stack = [(Q(0), Q(1), 0, refine)]
    count = 0
    while stack:
        a, b, depth, extra = stack.pop()
        entropy = min(entropy_lo(a), entropy_lo(b))
        upper = (1 - a) * omega_hi(b) - RESERVE * entropy
        ok = upper < Q(".499")
        if ok and not extra:
            count += 1
            continue
        require(depth < 32, "uncertified interval for .499")
        mid = (a + b) / 2
        extra -= int(ok)
        stack.extend(((a, mid, depth + 1, extra), (mid, b, depth + 1, extra)))
    print(f"PASS: independent .499 comparison on {count} closed intervals")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=(0, 1, 2), default=0)
    peak()
    rounded(parser.parse_args().refine)
