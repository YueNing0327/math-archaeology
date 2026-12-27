"""Directed interval certificate for eight-small.md (both nonzero endpoints).

The compression loss mu*integral min(l,A0*v) and the physical payment A
are assumptions.  A0, not A, also determines the overlap credit.
The small-ratio chord loss is charged at both nonzero endpoints.
"""

import argparse
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "finite-threshold"))
from ramp_constants import I, SCALE, interval, log_bounds, power, require


def enclosure(left, right):
    return I(interval(left).lo, interval(right).hi)


EXPONENT = enclosure("6.696", "6.70")
GAMMA = 1 - 1 / EXPONENT
LOG_TWO = log_bounds(interval(2))
OVERLAP = 12 * LOG_TWO
PAYMENT = Q("11.63")
HEIGHT_RATIO = Q(".695")
ROW_SCALE = HEIGHT_RATIO * PAYMENT
ALPHA = Q(".55")
SLOPE = Q(".613")
FACTOR = 1 + SLOPE
HORIZONTAL = Q("1.86")
LOSS = Q("5.70")
MU = Q(".27")
CURVATURE = Q(".09")
CHORD_LOSS = Q(".006")
BASE = Q(7, 6) + SLOPE * HORIZONTAL + CHORD_LOSS


def verify_constants():
    require(interval(".693").hi < LOG_TWO.lo <= LOG_TWO.hi < interval(".694").lo,
            "log 2")
    require(8 * SCALE < OVERLAP.lo <= OVERLAP.hi < 9 * SCALE and ROW_SCALE > 8,
            "A0 and Lambda")
    require(6 * SCALE < EXPONENT.lo and (EXPONENT - 1).hi <= interval(LOSS).lo,
            "exponent and second layer bound")
    require((1 - GAMMA).lo > interval(".149").hi, "1/p")
    require((Q(7, 6) + LOG_TWO).hi < interval(HORIZONTAL).lo, "horizontal derivative")
    # 1/9 < rho=1/A0 < 1/8. No assertion of concavity on [0,rho].
    require(interval(FACTOR).hi < (4 * SLOPE * LOG_TWO).lo,
            "the previous curvature test does not apply")
    require((4 * SLOPE * LOG_TWO).hi < interval(FACTOR + CURVATURE).lo,
            "first interval upper curvature")
    require(CURVATURE / 16 < CHORD_LOSS, "half curvature times rho")
    require((4 * SLOPE * LOG_TWO).hi < interval(FACTOR * Q(9, 8)).lo,
            "second interval concavity")

    # z <= 1/2 gives Z <= 1/64 and 1/lambda <= A0 < 9 at both endpoints.
    require(Q(".149") / (2 * Q(65, 64)**2) > Q(1, 14), "a/Z")
    require(1 / (1 + Q(1, 64 * 8**6)) > Q(".999"), "r_Lambda")
    require(ALPHA * PAYMENT * Q(".999") - 1 > Q("5.39"), "sZ")
    require(ALPHA / HEIGHT_RATIO * Q(65, 64) / 8**5 < Q(".001"), "h2")
    # f(lambda) <= 2*c*lambda.
    require(BASE + 9 * MU + LOSS * Q(".001") + 2 * FACTOR * Q(".694") < 7,
            "J and f cost")
    require(9 * FACTOR < 15, "w")
    require(2**2 < 28 * 64 < 2**11 and 11 * LOG_TWO.hi < 8 * SCALE, "log 1792")
    require(Q(7 + 15 * 8, 64) < Q("5.39"), "tail")
    print("0 < z <= 1/2: PASS; a>Z/14, sZ>5.39, h2<.001, J+f cost<7, w<15")


def endpoint_parameters(ratio, f):
    # min(1/lambda,A0) = 1/lambda at each tested endpoint.
    stretch = power(interval(2), 2 * ratio)
    charge = BASE + MU / ratio + FACTOR * (1 - ratio) * f / ratio
    require(f.lo >= 0 and charge.lo > 0 and stretch.lo > 0, "endpoint factors")
    return ratio, stretch, charge


CUT = 1 / OVERLAP
ENDPOINTS = (
    endpoint_parameters(CUT, log_bounds(1 - CUT) + Q(1, 6)),
    endpoint_parameters(interval(Q(1, 2)), interval(0)),
)


def secant(x, gamma):
    return (power(1 + x, gamma) - 1) / (gamma * x)


def margins(left, right):
    z = enclosure(left, right)
    argument = power(z, EXPONENT)
    normalizer = power(1 + 1 / argument, GAMMA)
    r_scaled = power(1 + power(z / ROW_SCALE, EXPONENT), -GAMMA)
    s = ALPHA * PAYMENT * r_scaled * normalizer / z - 1 / argument
    h2_upper = (ALPHA / HEIGHT_RATIO) * normalizer * power(z / ROW_SCALE, EXPONENT - 1)
    # h decreases in Z and increases in gamma. Use both bounds.
    h = I(secant(argument.high(), GAMMA.low()).lo,
          secant(argument.low(), GAMMA.high()).hi)
    a = (1 - h).low()
    projection = ((1 - ALPHA) * normalizer).low()
    require(min(a.lo, h.lo, projection.lo) > 0, f"domain in [{left},{right}]")
    results = []
    for ratio, stretch, first_coefficient in ENDPOINTS:
        charge = h.high() * first_coefficient + LOSS * h2_upper
        # Positive log branch: bound u and w from above, a and D from below.
        # This remains valid at lambda=1/A0, where f > 0.
        mass = 1 - h.low() * (1 - ratio)
        u = (mass * stretch).high()
        w = (FACTOR * mass / ratio).high()
        difference = w - 2 * a
        require(difference.lo > 0, f"critical point in [{left},{right}]")
        first = w * log_bounds(u / a) - a * OVERLAP
        last = w * log_bounds(u / (a + projection))
        # Enlarge the domain of the logarithmic branch to all b>0.
        peak = (w * log_bounds(u * difference / (a * w))
                + 2 * a * log_bounds(2 * a * a / (projection * difference)))
        results.append(s.lo - charge.hi - max(0, first.hi, last.hi, peak.hi))
    return results


def lower_string(raw):
    digits = 10**14
    whole, fraction = divmod(raw * digits // SCALE, digits)
    return f"{whole}.{fraction:014d}"


def verify_cover(refine):
    count = 200 * 2**refine
    edges = [Q(1, 2) + Q(2 * j, count) for j in range(count + 1)]
    require(edges[0] == Q(1, 2) and edges[-1] == Q(5, 2), "coverage")
    gaps = [margins(left, right) for left, right in zip(edges, edges[1:])]
    worst = [min(values) for values in zip(*gaps)]
    require(len(worst) == 2 and min(worst) > 0, f"uncertified minima {worst}/{SCALE}")
    print("p in [6.696,6.70], z in [1/2,5/2]:", count, "closed boxes;",
          "minimum gaps at lambda=1/A0,1/2 >=", *(lower_string(v) for v in worst))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=[0, 1, 2], default=0)
    options = parser.parse_args()
    verify_constants()
    verify_cover(options.refine)
