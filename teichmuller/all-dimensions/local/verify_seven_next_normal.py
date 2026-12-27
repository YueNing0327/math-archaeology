"""Directed rational certificates for seven-next-normal.md; standard library only."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "finite-threshold"))
from ramp_constants import C, I, SCALE, exp_point, interval, log_bounds, power, require


D_MIN, D_MAX = Q(".1591"), Q(1, 6)
CAP, JOIN = Q(".7748"), Q(".398")
K, U = Q(".355"), Q("1.86")
P_HIGH = Q("7.141")
JOIN_TIME = 5 * log_bounds(interval(1 + JOIN))
START = ((1 + JOIN) * JOIN_TIME - 5 * JOIN) / JOIN - JOIN / (2 * K)
PLATEAU = START + JOIN / K
CAP_TIME = 5 * log_bounds(interval(1 + CAP))


def exponential(x):
    return I(exp_point(x.lo).lo, exp_point(x.hi).hi)


def clip(x, maximum):
    cap = interval(maximum)
    return I(max(0, min(x.lo, cap.lo)), max(0, min(x.hi, cap.hi)))


def negative_price(t):
    """Enclose B(t), B'(t); include all branches intersecting the input."""
    prices = []
    slopes = []
    if t.lo <= JOIN_TIME.hi:
        m = clip(K * (t - START), JOIN)
        prices.append(m * (t - START) - m * m / (2 * K))
        slopes.append(m)
    if t.hi >= JOIN_TIME.lo:
        m = clip(exponential(t / 5) - 1, CAP)
        prices.append(m * t - 5 * ((1 + m) * log_bounds(1 + m) - m))
        slopes.append(m)

    def hull(values):
        return I(min(x.lo for x in values), max(x.hi for x in values))

    return hull(prices), hull(slopes)


def constants():
    require((C - Q(".6931")).lo > 0 and (C - Q(".6932")).hi < 0, "log 2")
    require((1 + C + D_MAX - U).hi < 0, "length derivative")
    require(0 < JOIN < CAP < 1 and (1 + CAP) / 5 < K, "caps and curvature")
    require((START - Q(".323")).lo > 0 and (START - Q(".324")).hi < 0, "start")
    require(PLATEAU.hi < JOIN_TIME.lo < JOIN_TIME.hi < CAP_TIME.lo, "dual join")
    require((START + CAP / (2 * K) - 1).lo > 0, "exponential budget")
    require(K * (1 + 3 * D_MAX)**2 < 1 and exp_point(SCALE).hi < 3 * SCALE,
            "irregular chord below one")
    require(K * U**2 < 1 + K * (1 - Q(".324")) and PLATEAU.lo > SCALE,
            "irregular chord above one")
    require(D_MIN / (D_MIN + Q(".6932")) > Q(".18")
            and D_MAX / (D_MAX + Q(".6931")) < Q(".2"), "width split")
    require((4*K-1)/Q(".18") + (P_HIGH**2-1)*Q(".82")**6 < 18,
            "long-line curvature")
    require(D_MIN < Q(".18") and Q(3, 4) + D_MIN > 1 - 1 / P_HIGH,
            "long-line endpoints")
    require((-log_bounds(interval(".6")) - Q(1, 2)).lo > 0, "endpoint logarithm")


@lru_cache(None)
def line_gap(v):
    x = interval(v)
    t = -log_bounds(x) + D_MIN * (1 - x) / x
    price, _ = negative_price(t)
    m = (1 - 1 / P_HIGH) * (1 - x) * (1 - power(1 - x, interval(P_HIGH)))
    return (x * (t + price) - m).lo


@lru_cache(None)
def rebate_values(beta):
    x = interval(beta)
    xi = D_MAX * (1 - x) / x
    xi = I(min(xi.lo, C.lo), min(xi.hi, C.hi))
    t = -log_bounds(x) + xi
    price, m = negative_price(t)
    return x - 1 - log_bounds(x) + price, (1 + xi) * m + m * m / 2


def cover(left, right, gap, minimum, refine, label):
    stack = [(left, right, 0, refine)]
    leaves, worst = 0, SCALE
    while stack:
        l, r, depth, extra = stack.pop()
        floor = gap(l, r)
        good = floor > interval(minimum).hi
        if good and not extra:
            leaves += 1
            worst = min(worst, floor)
            continue
        require(depth < 22, f"{label} fails on [{l},{r}]")
        mid = (l + r) / 2
        extra -= int(good)
        stack.extend(((l, mid, depth + 1, extra), (mid, r, depth + 1, extra)))
    print(label, leaves, "closed intervals; minimum x 1e-12 >=", worst * 10**12 // SCALE)


def widths_and_rebate(refine):
    def interpolation(l, r):
        return min(line_gap(l), line_gap(r)) - interval(18 * (r-l)**2 / 8).hi

    def rebate(l, r):
        return rebate_values(r)[0].lo - rebate_values(l)[1].hi

    cover(Q(".18"), Q(".6"), interpolation, Q(".000005"), refine, "long lines")
    require((log_bounds(interval(10)) - Q(".9") - (1+C)*CAP).lo > 0,
            "small beta")
    require((log_bounds(interval(Q(5, 4))) + D_MAX / 4 - START).hi < 0,
            "large beta")
    cover(Q(".1"), Q(".8"), rebate, Q(".001"), refine, "rebate")


def marginal():
    def tangent(z, m, mode):
        r = exponential(-interval(z))
        v = 1 + (U-1)*r
        distance = z + U - v
        if mode == "constant":
            slope, rate = interval(m), interval(0)
        elif mode == "exponential":
            slope = (1 + m)*exponential(-distance/5) - 1
            rate = (1 + slope)/5
        else:
            slope = m - K*distance
            rate = interval(K)
        require(slope.lo > 0, "tangent in positive branch")
        value = U*m - z - r*v*slope
        derivative = -1 + r*(2*v - 1)*slope + r*v*v*rate
        return value, derivative

    low, high = Q(".25"), Q(".7")
    for z, sign in ((low, 1), (high, -1)):
        value, derivative = tangent(z, CAP, "linear")
        require((value - Q(".478")).hi < 0 and (sign*derivative).lo > 0,
                "outer tangent")
    # Positive tags use m <= 1.  A tangent of negative slope bounds the
    # full half-line by its intercept at zero.
    z = Q(".65")
    value, derivative = tangent(z, Q(1), "constant")
    require(derivative.hi < 0 and (value - z*derivative - Q(".47")).hi < 0,
            "positive tags")
    require((exponential(-interval(low)) * 5*K - 1 - JOIN).hi < 0,
            "middle slope monotonicity")
    distance = high + (U-1)*(1-exponential(-interval(high)))
    require((CAP_TIME - distance - JOIN_TIME).lo > 0, "exponential continuation")
    # If m <= JOIN, the coarse Lipschitz envelope suffices.
    require(U * JOIN - Q(".27") < Q(".48"), "low slope, z >= .27")
    value, derivative = tangent(Q(".27"), JOIN, "linear")
    require(derivative.lo > 0 and (value - Q(".48")).hi < 0, "low slope, z <= .27")
    z = Q(".5185")
    value, derivative = tangent(z, CAP, "exponential")
    upper = max((value + (end-z)*derivative).hi for end in (low, high))
    require(upper < interval(".48").lo, "middle tangent")
    print("Middle tangent upper x 1e-12 <=", -((-upper * 10**12) // SCALE))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=range(3), default=0)
    options = parser.parse_args()
    constants()
    widths_and_rebate(options.refine)
    marginal()
    print("PASS: scalar bounds for the joined price, not a two-layer theorem")


if __name__ == "__main__":
    main()
