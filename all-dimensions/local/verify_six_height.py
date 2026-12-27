"""Uniform fine-kernel entropy bounds for six-height.md.

Only integer interval operations are imported. Each accepted interval
uses a midpoint lower bound and an enclosure of the full derivative.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "finite-threshold"))
from ramp_constants import C, I, SCALE, interval, log_bounds, power, require


LEFT, RIGHT = Q(".08"), Q(".85")
MINIMUM_COST = Q(".62")
CERTIFICATES = (
    # exponent cap, entropy upper bound
    ("7.916330326734", ".62253350"),
    ("7.92", ".623"),
    ("8", ".62523"),
)


def constants():
    require(3 * Q(".23") * SCALE < C.lo, "rho <= 1/6")
    require(16 < 2 * 3**2, "linear cap near zero")
    require((-MINIMUM_COST * log_bounds(interval(LEFT))).lo > Q(3, 2) * SCALE,
            "short columns")
    require(MINIMUM_COST * RIGHT > Q(1, 2), "long columns")
    require((-log_bounds(1-interval(RIGHT))).hi < 3 * RIGHT * SCALE,
            "ratio of the complementary entropy")
    for x in (LEFT, RIGHT):
        require((-x * log_bounds(interval(x))).lo > Q(1, 8) * SCALE,
                "middle-column entropy")
    print("PASS: analytic tails and all column ranges, 0 < d <= .23")


def kernel_and_derivative(u, exponent):
    """Enclose K and K' at u (the entire interval), exponent is rational."""
    r = 1-u
    gamma = 1-1/exponent
    e = (exponent-1)/(1+gamma)
    a = power(r, interval(e))
    b = power(r, interval(exponent))
    common = power(1-a, interval(1+gamma)) / power(1-b, interval(gamma))
    derivative = common * (-1 + (exponent-1)*(a/(1-a)-b/(1-b)))
    return r*common, derivative


def gap(u, exponent, cost):
    kernel, _ = kernel_and_derivative(u, exponent)
    return -2*cost*u*log_bounds(u)-kernel


def interval_margin(left, right, exponent, cost):
    domain = I(interval(left).lo, interval(right).hi)
    _, derivative = kernel_and_derivative(domain, exponent)
    slope = -2*cost*(1+log_bounds(domain))-derivative
    radius = (right-left)/2
    supremum = max(-slope.lo, slope.hi)
    value = gap(interval((left+right)/2), exponent, cost)
    return (value - radius*I(supremum, supremum)).lo


def certify(exponent, cost, refine):
    require(1 < exponent <= 8 and MINIMUM_COST <= cost < 1, "parameters")
    pending = [(LEFT, RIGHT, 0, refine)]
    count, maximum_depth, minimum = 0, 0, SCALE
    while pending:
        left, right, depth, extra = pending.pop()
        lower = interval_margin(left, right, exponent, cost)
        if lower > 0 and extra == 0:
            count += 1
            maximum_depth = max(maximum_depth, depth)
            minimum = min(minimum, lower)
            continue
        require(depth < 32, f"uncertified: p={exponent}, u={left}..{right}")
        mid = (left+right)/2
        extra -= int(lower > 0)
        pending.extend([(left, mid, depth+1, extra), (mid, right, depth+1, extra)])
    print(f"p <= {exponent}, C={cost}: {count} closed intervals, "
          f"max depth {maximum_depth}, min gap x 10^15 >= {minimum*10**15//SCALE}")


def lower_witnesses():
    for exponent, cost in (("7.90", ".62"), ("7.916330326732", ".62253349")):
        witness = gap(interval(".49685"), Q(exponent), Q(cost))
        require(witness.hi < 0, "strict lower witness")
        print(f"p >= {exponent}, u=.49685: C_opt > {cost}, "
              f"witness gap x 10^15 >= {-witness.hi*10**15//SCALE}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=range(3), default=0)
    args = parser.parse_args()
    constants()
    for upper_p, upper_cost in CERTIFICATES:
        certify(Q(upper_p), Q(upper_cost), args.refine)
    lower_witnesses()
    print("PASS: fine second-layer kernel and entropy constants")
