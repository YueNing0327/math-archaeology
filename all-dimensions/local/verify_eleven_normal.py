"""Rational interval certificates for eleven-normal.md.

Only the elementary power and series bounds are reused. This is not a
certificate of the compression step or of the two-layer budget.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q

from verify_fifteen_normal import (
    exponential_bounds, gap_and_slope, h_and_slope, log_one_plus,
)
from verify_thirteen_normal import minus_log_one_minus, negative_exponential_lower


M, D = Q(".377"), Q(1, 6)
LAMBDA, START = Q("5.3"), Q(".30")
P_LO, P_HI, P_TEN = Q("6.06"), Q("6.061"), Q("6.08")
Q_LO, Q_HI = Q(".374"), Q(".376")
T_LO, T_HI = Q(".360"), Q(".361")


def dual_cost(a):
    low, high = minus_log_one_minus(a)
    return LAMBDA * (a - (1 - a) * high), LAMBDA * (a - (1 - a) * low)


def shift(a):
    c_low, c_high = (9 * ((1 + a) * v - a) for v in log_one_plus(a))
    e_low, e_high = dual_cost(a)
    return (c_low - e_high) / a, (c_high - e_low) / a


def constants():
    assert exponential_bounds(Q(".6931"))[1] < 2 < exponential_bounds(Q(".6932"))[0]
    assert Q(".19") < D / (Q(".6932") + D) < D / (Q(".6931") + D) < Q(".2")
    assert exponential_bounds(Q("2.3"))[1] < 10
    assert exponential_bounds(Q("2.34"))[0] > 2 + 2 * Q(".6932") / D
    assert 4 < LAMBDA and 1 + Q(".6932") + D < 2
    assert 0 < Q_LO < Q_HI < M < 1
    assert 6 <= P_LO < P_HI < P_TEN < Q("6.25")
    assert 1 - 1 / P_TEN < Q(".6931") + D
    assert 1 - negative_exponential_lower((Q("2.34") - START) / LAMBDA) < Q_LO
    assert 1 + D / Q(".19") < 2 and (P_TEN ** 2 - 1) * Q(".81") ** 5 < 13
    # x^(p-1) >= .8^5 * .8^(1/4) when x >= .8 and p <= 6.25.
    assert Q(".94") ** 4 < Q(".8")
    assert Q(".8") ** 5 * Q(".94") * (1 + Q(12, 5)) > 1
    assert 9 * Q(".6931") > P_TEN - 1
    print("exact: shape, cap, long-line curvature and short-line concavity")


def contact():
    lower = shift(Q_LO)[0]
    upper = shift(Q_HI)[1]
    derivative = 9 * log_one_plus(Q_HI)[0] - LAMBDA * minus_log_one_minus(Q_HI)[1]
    assert (derivative - upper) / Q_HI > Q(".033")
    assert START < T_LO < lower < upper < T_HI
    v_lo, v_hi = Q(".1135"), Q(".114")
    assert Q(2) ** (1 - 9) < v_lo < v_hi < Q(".19")
    gap, slope = gap_and_slope(9, v_lo, P_LO)
    assert gap[0] > Q(".00008")
    assert -Q(".0021") < slope[0] <= slope[1] < Q(".0021")
    assert Q(".00008") - 9 * Q(".0021") ** 2 / 2 > 0
    gap, slope = gap_and_slope(9, v_lo, P_HI)
    assert gap[1] < -Q(".0004") and slope[0] > Q(".0016")
    assert gap_and_slope(9, v_hi, P_LO)[1][1] < -Q(".0022")
    assert (1 + Q_LO) ** 9 < 2 / v_hi < 2 / v_lo < (1 + Q_HI) ** 9
    print("exact: n=11 contact, dual monotonicity and shift")


def dimension_ten():
    a = Q(".18")
    assert (8 - LAMBDA) * a / 2 < START
    assert T_HI - a / (2 * (1 + a)) < START
    assert Q_HI * START + dual_cost(Q_HI)[1] < Q(".546")
    v = Q(".1125")
    assert exponential_bounds(Q("2.8779"))[1] < 2 / v < exponential_bounds(Q("2.90"))[0]
    (_, slope_lo), (h_hi, slope_hi) = h_and_slope(v, P_TEN)
    assert h_hi < Q("3.402") and Q("1.373") < slope_lo <= slope_hi < 1 + Q_HI
    assert (1 + Q_HI) * Q("2.8779") - Q("3.402") - Q(".003") * Q(".60") > Q(".546")
    print("exact: n=10 dual inequality and p=6.08 supporting line")


def long_lines(mesh):
    assert mesh % 100 == 0
    margin = Q(".0004")
    for j in range(19 * mesh // 100, mesh // 2 + 1):
        v = Q(j, mesh)
        t = D * (1 - v) / v + sum((1 - v) ** i / i for i in range(1, 65))
        t = Q((10 ** 10 * t) // 1, 10 ** 10)
        for p, b in ((P_HI, T_HI), (P_TEN, START)):
            w = max(0, t - b) / LAMBDA
            price = LAMBDA * (w - 1 + negative_exponential_lower(w))
            h_hi = h_and_slope(v, p)[1][0]
            assert v * (t + price - h_hi) > margin, (v, p)
    lower = margin - Q(13, 8 * mesh ** 2)
    assert lower > 0
    print(f"exact: {31*mesh//100} closed intervals per group; continuous margin > {lower}")


def negative_price():
    assert START + M * LAMBDA / 2 > 1
    assert 3 * Q(".6931") - 1 > (1 + Q(".6932")) * M
    assert minus_log_one_minus(Q(".2"))[1] + D / 4 < START
    for j in range(2, 16):
        left, right = Q(j, 20), Q(j + 1, 20)
        extra = min(Q(".6932"), D * (1 - left) / left)
        argument = minus_log_one_minus(1 - left)[1] + extra
        charge = (1 + extra) * min(M, max(0, argument - START) / LAMBDA)
        reserve = right - 1 + minus_log_one_minus(1 - right)[0]
        assert reserve - charge > Q(".011")
    print("exact: exponential budget and 14 closed tangential-derivative intervals")


def certify(refine):
    constants()
    contact()
    dimension_ten()
    long_lines(100 * 2 ** refine)
    negative_price()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=range(4), default=0)
    certify(parser.parse_args().refine)
