"""Rational certificates for ten-normal.md.

All endpoints are exact fractions. Only elementary series and power
enclosures are imported from the earlier normal certificates.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q

from verify_fifteen_normal import (
    exponential_bounds, gap_and_slope, h_and_slope, log_one_plus,
)
from verify_thirteen_normal import minus_log_one_minus, negative_exponential_lower


M, D = Q(".431"), Q(".173")
KAPPA, LAMBDA = Q("1.58"), Q("3.125")
P_LO, P_HI, P_NINE = Q("6.208"), Q("6.209"), Q("6.21")
Q_LO = Q(".430")
T_LO, T_HI, START = Q(".599"), Q(".600"), Q(".58")


def dual_cost(a):
    x = KAPPA * a
    low, high = minus_log_one_minus(x)
    return tuple(LAMBDA * (x - (1 - x) * v) / KAPPA ** 2 for v in (high, low))


def shift(a):
    c_low, c_high = (8 * ((1 + a) * v - a) for v in log_one_plus(a))
    e_low, e_high = dual_cost(a)
    return (c_low - e_high) / a, (c_high - e_low) / a


def slope_bound(upper):
    w = KAPPA * max(0, upper - START) / LAMBDA
    return min(M, (1 - negative_exponential_lower(w)) / KAPPA)


def constants():
    assert exponential_bounds(Q(".6931"))[1] < 2 < exponential_bounds(Q(".6932"))[0]
    assert Q(".19") < D / (Q(".6932") + D) < D / (Q(".6931") + D) < Q(".2")
    assert exponential_bounds(Q("2.3"))[1] < 10
    assert exponential_bounds(Q("2.31"))[0] > 2 + 2 * Q(".6932") / D
    assert 0 < Q_LO < M < 1 and KAPPA * M < 1
    assert 6 <= P_LO < P_HI < P_NINE < Q("6.25")
    assert 1 - 1 / P_NINE < Q(".6931") + D
    assert slope_bound(Q("2.31")) < Q_LO
    assert D < Q(".19") and 4 > LAMBDA
    assert (4 / LAMBDA - 1) / Q(".19") + (P_NINE ** 2 - 1) * Q(".81") ** 5 < 15
    assert Q(".94") ** 4 < Q(".8")
    assert Q(".8") ** 5 * Q(".94") * (1 + Q(12, 5)) > 1
    assert 8 * Q(".6931") > P_NINE - 1
    print("exact: shape, cap, long-line curvature and short-line concavity")


def irregular_chord():
    # When xi <= 1 use b/x <= d/x <= d*e. When xi >= 1 use the slope.
    assert exponential_bounds(Q(1))[1] < 3 and (1 + 3 * D) ** 2 < LAMBDA
    w = KAPPA * (1 - T_HI) / LAMBDA
    assert min(Q_LO, w / (KAPPA * (1 + w))) > Q(".1")
    assert (1 - KAPPA * Q(".1")) / LAMBDA < Q(".27")
    assert 1 + Q(".6932") + D < Q("1.867") and Q(".27") * Q("1.867") ** 2 < 1
    print("exact: irregular-line chord on both sides of xi=1")


def contact():
    lower = shift(Q_LO)[0]
    upper = shift(M)[1]
    derivative = 8 * log_one_plus(M)[0] - LAMBDA * minus_log_one_minus(KAPPA * M)[1] / KAPPA
    assert (derivative - upper) / M > Q(".017")
    assert START < T_LO < lower < upper < T_HI
    v_lo, v_hi = Q(".1138"), Q(".1142")
    assert Q(2) ** (1 - 8) < v_lo < v_hi < Q(".19")
    gap, slope = gap_and_slope(8, v_lo, P_LO)
    assert gap[0] > Q(".00023")
    assert -Q(".0014") < slope[0] <= slope[1] < Q(".0014")
    assert Q(".00023") - 8 * Q(".0014") ** 2 / 2 > 0
    gap, slope = gap_and_slope(8, v_lo, P_HI)
    assert gap[1] < -Q(".00024") and slope[0] > Q(".0009")
    assert gap_and_slope(8, v_hi, P_LO)[1][1] < -Q(".0022")
    assert (1 + Q_LO) ** 8 < 2 / v_hi < 2 / v_lo < (1 + M) ** 8
    print("exact: n=10 contact, dual monotonicity and shift")


def dimension_nine():
    a = Q(".05")
    assert (7 - LAMBDA) * a / 2 < START
    assert T_HI - a / (2 * (1 + a)) < START
    assert M * START + dual_cost(M)[1] < Q(".647")
    v = Q(".1138")
    assert exponential_bounds(Q("2.866"))[1] < 2 / v < exponential_bounds(Q("2.90"))[0]
    (_, slope_lo), (h_hi, slope_hi) = h_and_slope(v, P_NINE)
    assert h_hi < Q("3.448") and Q("1.430") < slope_lo <= slope_hi < 1 + M
    assert (1 + M) * Q("2.866") - Q("3.448") - Q(".001") * Q(".60") > Q(".647")
    print("exact: n=9 dual inequality and p=6.21 supporting line")


def long_lines(mesh):
    assert mesh % 100 == 0
    margin = Q(".00012")
    for j in range(19 * mesh // 100, mesh // 2 + 1):
        v = Q(j, mesh)
        t = D * (1 - v) / v + sum((1 - v) ** i / i for i in range(1, 65))
        t = Q((10 ** 10 * t) // 1, 10 ** 10)
        w = KAPPA * max(0, t - T_HI) / LAMBDA
        price = LAMBDA * (w - 1 + negative_exponential_lower(w)) / KAPPA ** 2
        h_hi = h_and_slope(v, P_NINE)[1][0]
        assert v * (t + price - h_hi) > margin, v
    lower = margin - Q(15, 8 * mesh ** 2)
    assert lower > 0
    print(f"exact: {31*mesh//100} shared closed intervals; continuous margin > {lower}")


def negative_price():
    assert START + M * LAMBDA / 2 > 1
    assert 3 * Q(".6931") - 1 > (1 + Q(".6932")) * M
    assert minus_log_one_minus(Q(".2"))[1] + D / 4 < START
    for j in range(2, 16):
        left, right = Q(j, 20), Q(j + 1, 20)
        extra = min(Q(".6932"), D * (1 - left) / left)
        argument = minus_log_one_minus(1 - left)[1] + extra
        charge = (1 + extra) * slope_bound(argument)
        reserve = right - 1 + minus_log_one_minus(1 - right)[0]
        assert reserve - charge > Q(".013")
    print("exact: exponential budget and 14 tangential-derivative intervals")


def certify(refine):
    constants()
    irregular_chord()
    contact()
    dimension_nine()
    long_lines(200 * 2 ** refine)
    negative_price()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=range(4), default=0)
    certify(parser.parse_args().refine)
