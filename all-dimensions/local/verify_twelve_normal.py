"""Exact contact and line-price certificate for twelve-normal.md.

No arbitrary-label supermodularity assertion. No call to earlier parameter
certificates: only integer-root and rational-series arithmetic is reused.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q

from verify_fifteen_normal import (
    exponential_bounds, gap_and_slope, h_and_slope, log_one_plus,
)
from verify_thirteen_normal import minus_log_one_minus, negative_exponential_lower


M, D = Q(".334"), Q(1, 6)
KAPPA, LAMBDA = Q("1.25"), Q("5.8")
START, CURVATURE = Q(".25"), Q(".173")
P_LOW, P_HIGH = Q("5.946"), Q("5.947")
Q_LOW, Q_HIGH = Q(".332"), Q(".333")
T_LOW, T_HIGH = Q(".368"), Q(".369")


def nonlinear_cost(a):
    x = KAPPA * a
    low, high = minus_log_one_minus(x)
    return tuple(LAMBDA * (x - (1 - x) * t) / KAPPA ** 2 for t in (high, low))


def shift_and_derivative(r, a):
    lo, hi = log_one_plus(a)
    c_lo, c_hi = r * ((1 + a) * lo - a), r * ((1 + a) * hi - a)
    e_lo, e_hi = nonlinear_cost(a)
    low, high = (c_lo - e_hi) / a, (c_hi - e_lo) / a
    de_lo, de_hi = (LAMBDA * y / KAPPA for y in minus_log_one_minus(KAPPA * a))
    return (low, high), ((r * lo - de_hi - high) / a, (r * hi - de_lo - low) / a)


def constants():
    assert exponential_bounds(Q(".6931"))[1] < 2 < exponential_bounds(Q(".6932"))[0]
    assert D / (Q(".6932") + D) > Q(".19") and D / (Q(".6931") + D) < Q(".2")
    assert exponential_bounds(Q("2.3"))[1] < 10
    assert exponential_bounds(Q("2.34"))[0] > 2 + 2 * Q(".6932") / D
    assert KAPPA * M < 1 and 1 / LAMBDA < CURVATURE and 4 * CURVATURE < 1
    assert D < Q(".19") and 1 + Q(".6932") + D < 2
    assert Q(5, 6) < Q(".6931") + D
    assert 35 * Q(".81") ** 4 < 16
    assert 5 < P_LOW < P_HIGH < 6
    assert Q(".8") ** 5 * (1 + 2 * P_LOW / 5) > 1
    assert Q(2) ** -9 < Q(".113") < Q(".1137") < Q(".19")
    assert 10 * Q(".6931") > 5
    w = KAPPA * (Q("2.34") - START) / LAMBDA
    assert (1 - negative_exponential_lower(w)) / KAPPA < Q_LOW
    print("exact: shape, curvature, long-line slope and short-line concavity")


def dual_bounds():
    assert Q_LOW < Q_HIGH <= M and START < T_LOW
    assert T_LOW < shift_and_derivative(10, Q_LOW)[0][0]
    shift, slope = shift_and_derivative(10, Q_HIGH)
    assert shift[1] < T_HIGH and slope[0] > Q(".024")
    a = Q(".28")
    shift, slope = shift_and_derivative(9, a)
    assert shift[1] < Q(".229") and -Q(".021") < slope[0] <= slope[1] < 0
    assert Q(".229") + a * Q(".021") < START
    print("exact: both cycle bounds; T_10'(.333) > .024")


def contact():
    v0, v_lo, v_hi = Q(".1135"), Q(".113"), Q(".1137")
    gap, slope = gap_and_slope(10, v0, P_LOW)
    assert gap[0] > Q(".000075")
    assert -Q(".0002") < slope[0] <= slope[1] < Q(".0002")
    assert Q(".000075") - 5 * Q(".0002") ** 2 > 0
    assert gap_and_slope(10, v0, P_HIGH)[0][1] < -Q(".0004")
    assert gap_and_slope(10, v_lo, P_HIGH)[1][0] > Q(".004")
    assert gap_and_slope(10, v_hi, P_LOW)[1][1] < -Q(".0014")
    assert (1 + Q_LOW) ** 10 < 2 / v_hi < 2 / v_lo < (1 + Q_HIGH) ** 10
    print("exact: 5.946 < R_12 < 5.947, contact and slope brackets")


def special():
    assert M * START + nonlinear_cost(M)[1] < Q(".465")
    v = Q(".111")
    assert exponential_bounds(Q("2.891"))[1] < 2 / v < exponential_bounds(Q("2.90"))[0]
    (_, slope_lo), (h_hi, slope_hi) = h_and_slope(v, Q(6))
    assert h_hi < Q("3.38") and Q("1.333") < slope_lo <= slope_hi < 1 + M
    assert (1 + M) * Q("2.891") - Q("3.38") - Q(".001") * Q(".60") > Q(".465")
    print("exact: r=9, p <= 6 supporting line")


def long_lines(mesh):
    groups = ((P_HIGH, T_HIGH), (Q(6), START))
    assert mesh % 100 == 0
    node_margin = Q(".0009")
    for j in range(19 * mesh // 100, mesh // 2 + 1):
        v = Q(j, mesh)
        t = D * (1 - v) / v + sum((1 - v) ** i / i for i in range(1, 65))
        t = Q((10 ** 10 * t) // 1, 10 ** 10)
        for p, shift in groups:
            h_hi = h_and_slope(v, p)[1][0]
            w = KAPPA * max(0, t - shift) / LAMBDA
            correction = LAMBDA * (w - 1 + negative_exponential_lower(w)) / KAPPA ** 2
            assert v * (t + correction - h_hi) > node_margin, (v, p)
    margin = node_margin - Q(16, 8 * mesh ** 2)
    assert margin > 0
    print(f"exact: {31*mesh//100} intervals per group; continuous margin > {margin}")


def negative_price():
    assert START + M / (2 * CURVATURE) > 1
    assert 3 * Q(".6931") - 1 > (1 + Q(".6932")) * M
    assert minus_log_one_minus(Q(".15"))[1] + D * Q(3, 17) < START
    for j in range(2, 17):
        left, right = Q(j, 20), Q(j + 1, 20)
        extra = min(Q(".6932"), D * (1 - left) / left)
        argument = minus_log_one_minus(1 - left)[1] + extra
        charge = (1 + extra) * min(M, CURVATURE * max(0, argument - START))
        reserve = right - 1 + minus_log_one_minus(1 - right)[0]
        assert reserve - charge > Q(".0045")
    print("exact: exponential budget and 15 closed tangential-derivative intervals")


def certify(refine):
    constants()
    dual_bounds()
    negative_price()
    long_lines(100 * (2 ** refine))
    contact()
    special()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=range(4), default=0)
    certify(parser.parse_args().refine)
