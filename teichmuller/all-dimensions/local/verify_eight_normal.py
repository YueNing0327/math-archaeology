"""Exact rational certificates for eight-normal.md. No assumed contact location."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache

from verify_fifteen_normal import (
    exponential_bounds, gap_and_slope, h_and_slope, log_one_plus,
)
from verify_thirteen_normal import minus_log_one_minus, negative_exponential_lower


M, D = Q(".613"), Q(1, 6)
KAPPA, LAMBDA = Q(".10"), Q("4.12")
P_LO, P_HI, P_SEVEN = Q("6.696"), Q("6.697"), Q("6.70")
Q_LO, Q_HI = Q(".611"), Q(".612")
T_LO, T_HI, START = Q(".258"), Q(".259"), Q(".256")


def dual_cost(a):
    x = KAPPA * a
    low, high = minus_log_one_minus(x)
    return tuple(LAMBDA * (x - (1 - x) * v) / KAPPA ** 2 for v in (high, low))


def shift(a):
    c_low, c_high = (6 * ((1 + a) * v - a) for v in log_one_plus(a))
    e_low, e_high = dual_cost(a)
    return (c_low - e_high) / a, (c_high - e_low) / a


def shift_derivative_lower(a):
    slope = 6 * log_one_plus(a)[0] - LAMBDA * minus_log_one_minus(KAPPA * a)[1] / KAPPA
    return (slope - shift(a)[1]) / a


def slope_bound(upper):
    w = KAPPA * max(0, upper - START) / LAMBDA
    return min(M, (1 - negative_exponential_lower(w)) / KAPPA)


def constants():
    assert exponential_bounds(Q(".6931"))[1] < 2 < exponential_bounds(Q(".6932"))[0]
    assert Q(".19") < D / (Q(".6932") + D) < D / (Q(".6931") + D) < Q(".2")
    assert exponential_bounds(Q("2.3"))[1] < 10
    assert exponential_bounds(Q("2.34"))[0] > 2 + 2 * Q(".6932") / D
    assert 0 < Q_LO < Q_HI < M < 1 and KAPPA * M < 1
    assert 6 <= P_LO < P_HI < P_SEVEN == Q("6.70")
    assert 1 - 1 / P_SEVEN < Q(".6931") + D
    assert slope_bound(Q("2.34")) < Q_LO
    assert D < Q(".19") and 1 + Q(".6932") + D < 2 and 4 < LAMBDA
    assert (P_SEVEN ** 2 - 1) * Q(".81") ** 5 < 16
    assert Q(".84") ** 10 < Q(".8") ** 7
    assert Q(".8") ** 5 * Q(".84") * (1 + 2 * P_LO / 5) > 1
    assert Q(2) ** (1 - 6) == Q(1, 32) and 4 * 32 == 2 ** 7
    assert 7 * (2 - 1) - 1 > P_SEVEN - 1
    print("exact: shape, slope cap, irregular chord, curvature and small-v branch")


def dual_bounds():
    # The seven-dimensional branch uses M > Q_HI. Check monotonicity up to M.
    assert shift_derivative_lower(Q_HI) > Q(".006")
    assert shift_derivative_lower(M) > Q(".005")
    assert START < T_LO < shift(Q_LO)[0] and shift(M)[1] < T_HI
    a = Q(".05")
    assert (5 - LAMBDA) * a / 2 < START
    assert T_HI - a / (2 * (1 + a)) < START
    print("exact: both dual inequalities, including slopes through .613")


def contact():
    v_lo, v_hi = Q(".114"), Q(".1142")
    assert Q(1, 32) < v_lo < v_hi < Q(".19")
    gap, slope = gap_and_slope(6, v_lo, P_LO)
    assert gap[0] > Q(".00018")
    assert -Q(".0007") < slope[0] <= slope[1] < Q(".0007")
    assert Q(".00018") - 3 * Q(".0007") ** 2 > 0
    gap, slope = gap_and_slope(6, v_lo, P_HI)
    assert gap[1] < -Q(".00026") and slope[0] > Q(".0003")
    assert gap_and_slope(6, v_hi, P_LO)[1][1] < -Q(".0013")
    assert (1 + Q_LO) ** 6 < 2 / v_hi < 2 / v_lo < (1 + Q_HI) ** 6
    print("exact: 6.696 < R_8 < 6.697, contact and slope brackets")


def dimension_seven():
    assert M * START + dual_cost(M)[1] < Q(".94734")
    v = Q(".11403")
    assert exponential_bounds(Q("2.86444"))[1] < 2 / v < exponential_bounds(Q("2.90"))[0]
    (_, slope_lo), (h_hi, slope_hi) = h_and_slope(v, P_SEVEN)
    assert h_hi < Q("3.672954") and Q("1.61299") < slope_lo <= slope_hi < 1 + M
    assert (1 + M) * Q("2.86444") - Q("3.672954") - Q(".00001") * Q(".60") > Q(".94738")
    print("exact: n=7, p <= 6.70 short-line margin > .00004")


def long_lines(mesh):
    assert mesh % 100 == 0
    margin = Q(".0009")
    for j in range(19 * mesh // 100, mesh // 2 + 1):
        v = Q(j, mesh)
        t = D * (1 - v) / v + sum((1 - v) ** i / i for i in range(1, 65))
        t = Q((10 ** 10 * t) // 1, 10 ** 10)
        w = KAPPA * max(0, t - T_HI) / LAMBDA
        price = LAMBDA * (w - 1 + negative_exponential_lower(w)) / KAPPA ** 2
        h_hi = h_and_slope(v, P_SEVEN)[1][0]
        assert v * (t + price - h_hi) > margin, v
    lower = margin - Q(16, 8 * mesh ** 2)
    assert lower > 0
    print(f"exact: {31*mesh//100} shared intervals; continuous long-line margin > {lower}")


@lru_cache(None)
def charge_and_reserve(beta):
    # Round outwards before taking powers of the upper bound on -log(beta).
    low, high = minus_log_one_minus(1 - beta)
    scale = 10 ** 12
    upper = Q(-((-scale * high) // 1), scale)
    extra = min(Q(".6932"), D * (1 - beta) / beta)
    charge = (1 + extra) * slope_bound(upper + extra)
    return charge, beta - 1 + low


def negative_price(refine):
    assert START + M * LAMBDA / 2 > 1
    assert 3 * Q(".6931") - 1 > (1 + Q(".6932")) * M
    assert minus_log_one_minus(Q(".15"))[1] + D * Q(3, 17) < START
    stack = [(Q(".1"), Q(".85"), 0, 0)]
    count = max_depth = 0
    width = Q(0)
    while stack:
        left, right, depth, extra_levels = stack.pop()
        charge = charge_and_reserve(left)[0]
        reserve = charge_and_reserve(right)[1]
        passed = reserve - charge > Q(".001")
        if passed and extra_levels >= refine:
            count += 1
            width += right - left
            max_depth = max(max_depth, depth)
            continue
        assert depth < 24, (left, right)
        mid = (left + right) / 2
        next_levels = extra_levels + int(passed)
        stack.extend(((left, mid, depth + 1, next_levels),
                      (mid, right, depth + 1, next_levels)))
    assert width == Q(".75")
    print(f"exact: exponential budget; {count} tangential derivative intervals, "
          f"depth {max_depth}, continuous margin > .001 on [.1,.85]")


def certify(refine):
    constants()
    dual_bounds()
    long_lines(100 * 2 ** refine)
    contact()
    dimension_seven()
    negative_price(refine)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=range(4), default=0)
    certify(parser.parse_args().refine)
