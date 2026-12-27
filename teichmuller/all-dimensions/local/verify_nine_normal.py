"""Exact rational checks of the local normal and ring bounds in nine-normal.md.

No numerical contact point is assumed. Earlier scripts supply only the
elementary interval routines, not any of their dimension-specific checks.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q

from verify_fifteen_normal import (
    exponential_bounds, gap_and_slope, h_and_slope, log_one_plus,
)
from verify_thirteen_normal import minus_log_one_minus, negative_exponential_lower


M, D = Q(".506"), Q(1, 6)
KAPPA, LAMBDA = Q(".25"), Q("4.80")
P_LO, P_HI, P_EIGHT = Q("6.409"), Q("6.410"), Q("6.42")
Q_LO = Q(".505")
T_LO, T_HI, START = Q(".261"), Q(".262"), Q(".24")


def dual_cost(a):
    x = KAPPA * a
    low, high = minus_log_one_minus(x)
    return tuple(LAMBDA * (x - (1 - x) * v) / KAPPA ** 2 for v in (high, low))


def shift(a):
    c_low, c_high = (7 * ((1 + a) * v - a) for v in log_one_plus(a))
    e_low, e_high = dual_cost(a)
    return (c_low - e_high) / a, (c_high - e_low) / a


def slope_bound(upper):
    w = KAPPA * max(0, upper - START) / LAMBDA
    return min(M, (1 - negative_exponential_lower(w)) / KAPPA)


def constants():
    assert exponential_bounds(Q(".6931"))[1] < 2 < exponential_bounds(Q(".6932"))[0]
    assert Q(".19") < D / (Q(".6932") + D) < D / (Q(".6931") + D) < Q(".2")
    assert exponential_bounds(Q("2.3"))[1] < 10
    assert exponential_bounds(Q("2.34"))[0] > 2 + 2 * Q(".6932") / D
    assert 0 < Q_LO < M < 1 and KAPPA * M < 1
    assert Q("6.4") <= P_LO < P_HI < P_EIGHT < Q("6.5")
    assert 1 - 1 / P_EIGHT < Q(".6931") + D
    assert slope_bound(Q("2.34")) < Q_LO
    assert D < Q(".19") and 1 + Q(".6932") + D < 2 and 4 < LAMBDA
    assert (P_EIGHT ** 2 - 1) * Q(".81") ** 5 < 15
    # The p-1 exponent can now exceed 5.25. Use sqrt(.8) > .89.
    assert Q(".89") ** 2 < Q(".8")
    assert Q(".8") ** 5 * Q(".89") * (1 + 2 * Q("6.4") / 5) > 1
    # For v < 2^(1-7) the logarithmic bound alone is not enough.
    assert Q(2) ** (1 - 7) == Q(1, 64)
    assert 8 * (2 - 1) - 1 > P_EIGHT - 1
    print("exact: shape, cap, irregular chord, short/long curvature, small-v branch")


def contact():
    lower = shift(Q_LO)[0]
    upper = shift(M)[1]
    derivative = 7 * log_one_plus(M)[0] - LAMBDA * minus_log_one_minus(KAPPA * M)[1] / KAPPA
    assert (derivative - upper) / M > Q(".015")
    assert START < T_LO < lower < upper < T_HI
    v_lo, v_hi = Q(".114"), Q(".1142")
    assert Q(2) ** (1 - 7) < v_lo < v_hi < Q(".19")
    gap, slope = gap_and_slope(7, v_lo, P_LO)
    assert gap[0] > Q(".00013")
    assert -Q(".0008") < slope[0] <= slope[1] < Q(".0008")
    assert Q(".00013") - 7 * Q(".0008") ** 2 / 2 > 0
    gap, slope = gap_and_slope(7, v_lo, P_HI)
    assert gap[1] < -Q(".00032") and slope[0] > Q(".00037")
    assert gap_and_slope(7, v_hi, P_LO)[1][1] < -Q(".0011")
    assert (1 + Q_LO) ** 7 < 2 / v_hi < 2 / v_lo < (1 + M) ** 7
    print("exact: n=9 contact, dual monotonicity and shift")


def dimension_eight():
    a = Q(".05")
    assert (6 - LAMBDA) * a / 2 < START
    assert T_HI - a / (2 * (1 + a)) < START
    assert M * START + dual_cost(M)[1] < Q(".764")
    v = Q(".1135")
    assert exponential_bounds(Q("2.869"))[1] < 2 / v < exponential_bounds(Q("2.90"))[0]
    (_, slope_lo), (h_hi, slope_hi) = h_and_slope(v, P_EIGHT)
    assert h_hi < Q("3.552") and Q("1.505") < slope_lo <= slope_hi < 1 + M
    assert (1 + M) * Q("2.869") - Q("3.552") - Q(".001") * Q(".60") > Q(".764")
    print("exact: n=8 dual inequality and p=6.42 supporting line")


def long_lines(mesh):
    assert mesh % 100 == 0
    margin = Q(".0008")
    for j in range(19 * mesh // 100, mesh // 2 + 1):
        v = Q(j, mesh)
        t = D * (1 - v) / v + sum((1 - v) ** i / i for i in range(1, 65))
        t = Q((10 ** 10 * t) // 1, 10 ** 10)
        w = KAPPA * max(0, t - T_HI) / LAMBDA
        price = LAMBDA * (w - 1 + negative_exponential_lower(w)) / KAPPA ** 2
        h_hi = h_and_slope(v, P_EIGHT)[1][0]
        assert v * (t + price - h_hi) > margin, v
    lower = margin - Q(15, 8 * mesh ** 2)
    assert lower > 0
    print(f"exact: {31*mesh//100} shared closed intervals; continuous margin > {lower}")


def negative_price():
    assert START + M * LAMBDA / 2 > 1
    assert 3 * Q(".6931") - 1 > (1 + Q(".6932")) * M
    assert minus_log_one_minus(Q(".15"))[1] + D * Q(3, 17) < START
    for j in range(4, 34):
        left, right = Q(j, 40), Q(j + 1, 40)
        extra = min(Q(".6932"), D * (1 - left) / left)
        argument = minus_log_one_minus(1 - left)[1] + extra
        charge = (1 + extra) * slope_bound(argument)
        reserve = right - 1 + minus_log_one_minus(1 - right)[0]
        assert reserve - charge > Q(".004")
    print("exact: exponential budget and 30 tangential-derivative intervals")


def certify(refine):
    constants()
    contact()
    dimension_eight()
    long_lines(100 * 2 ** refine)
    negative_price()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=range(4), default=0)
    certify(parser.parse_args().refine)
