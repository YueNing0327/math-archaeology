"""Exact certificate for thirteen-normal.md; all decimals are rationals.

The imported arithmetic helpers use integer powers and finite Taylor series.
Neither the numerical value nor an assumed position of a contact is used.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q

from verify_fifteen_normal import (
    exponential_bounds, gap_and_slope, h_and_slope, log_one_plus,
)


M, D = Q(".301"), Q(".173")
K = Q("2.734")
ALPHA = Q("1.867") ** 2
START, CURVATURE = Q(".68"), Q(".287")
P_MAX = Q("5.87")
CONTACTS = (
    # r, alpha, P_low, P_high, q_low, q_high, t0_low, t0_high
    (11, ALPHA, "5.855", "5.857", ".298", ".2986", ".710", ".711"),
    (12, Q("4.2"), "5.782", "5.783", ".270", ".271", ".685", ".686"),
)


def minus_log_one_minus(x):
    """Positive series through term 100, plus a geometric tail."""
    assert 0 <= x < 1
    total = sum(x ** j / j for j in range(1, 101))
    return total, total + x ** 101 / (101 * (1 - x))


def negative_exponential_lower(x):
    """Odd Taylor polynomial, a lower bound for exp(-x) at all x >= 0."""
    assert x >= 0
    total = Q(1)
    for i in range(13, 0, -1):
        total = 1 - x * total / i
    return total


def nonlinear_cost(alpha, a):
    """Closed interval around E_alpha(a)."""
    x = K * a
    low, high = minus_log_one_minus(x)
    return tuple(alpha * (x - (1 - x) * t) / K ** 2 for t in (high, low))


def shift_bounds(r, alpha, q):
    c_low, c_high = (r * ((1 + q) * v - q) for v in log_one_plus(q))
    e_low, e_high = nonlinear_cost(alpha, q)
    return (c_low - e_high) / q, (c_high - e_low) / q


def constants():
    assert exponential_bounds(Q(".6931"))[1] < 2 < exponential_bounds(Q(".6932"))[0]
    assert 4 * D < Q(".6931")
    assert 1 + Q(".6932") + D < Q("1.867") and 2 * Q("1.867") - 1 == K
    assert D / (Q(".6932") + D) > Q(".19") and D / (Q(".6931") + D) < Q(".2")
    assert exponential_bounds(Q("2.3"))[1] < 10
    assert exponential_bounds(Q("2.31"))[0] > 2 + 2 * Q(".6932") / D
    assert K * M < 1 and 1 / ALPHA < CURVATURE
    assert 1 - 1 / P_MAX < Q(".6931") + D
    assert (4 * CURVATURE - 1) / Q(".19") + (P_MAX ** 2 - 1) * Q(".81") ** 4 < 16
    assert D < Q(".19") and Q(".8") ** 5 * (1 + 2 * Q("5.78") / 5) > 1
    assert Q(2) ** (1 - 11) < Q(".113") < Q(".1135") < Q(".19")
    assert 11 * Q(".6931") > P_MAX - 1
    w = K * (Q("2.31") - START) / ALPHA
    assert (1 - negative_exponential_lower(w)) / K < Q(".27")
    print("exact: shape, long-line cap, supermodularity, concavity")


def contact(r, alpha, p_lo, p_hi, q_lo, q_hi, t_lo, t_hi):
    assert r in (11, 12) and ALPHA <= alpha
    assert Q("5.78") <= p_lo < p_hi <= P_MAX
    assert Q(".27") <= q_lo < q_hi <= M
    assert START < t_lo < shift_bounds(r, alpha, q_lo)[0]
    upper = shift_bounds(r, alpha, q_hi)[1]
    assert upper < t_hi
    slope = r * log_one_plus(q_hi)[0] - alpha * minus_log_one_minus(K * q_hi)[1] / K
    assert (slope - upper) / q_hi > Q(".008")
    v_lo, v_hi = Q(".113"), Q(".1135")
    gap, derivative = gap_and_slope(r, v_lo, p_lo)
    assert gap[0] > Q(".00019")
    assert -Q(".003") < derivative[0] <= derivative[1] < Q(".003")
    assert Q(".00019") - r * Q(".003") ** 2 / 2 > 0
    gap, derivative = gap_and_slope(r, v_lo, p_hi)
    assert gap[1] < -Q(".0003") and derivative[0] > Q(".0006")
    assert gap_and_slope(r, v_hi, p_lo)[1][1] < -Q(".0012")
    assert (1 + q_lo) ** r < 2 / v_hi < 2 / v_lo < (1 + q_hi) ** r
    print(f"exact: r={r} contact, slope cap, shift and dual monotonicity")


def long_lines(mesh):
    # For r=10 use the same weaker t0 bound as r=11, but allow p=5.87.
    groups = ((ALPHA, P_MAX, Q(".711")), (Q("4.2"), Q("5.783"), Q(".686")))
    for r, alpha, _, upper_p, _, _, _, upper_t in CONTACTS:
        scale, p, shift = groups[r - 11]
        assert alpha == scale and Q(upper_p) <= p and Q(upper_t) <= shift
    assert all(5 <= p <= P_MAX and shift >= START for _, p, shift in groups)
    assert mesh % 100 == 0
    node_margin = Q(".0004")
    for j in range(19 * mesh // 100, mesh // 2 + 1):
        v = Q(j, mesh)
        t = D * (1 - v) / v + sum((1 - v) ** i / i for i in range(1, 65))
        t = Q((10 ** 10 * t) // 1, 10 ** 10)
        for alpha, p, shift in groups:
            h_hi = h_and_slope(v, p)[1][0]
            w = K * max(0, t - shift) / alpha
            correction = alpha * (w - 1 + negative_exponential_lower(w)) / K ** 2
            assert v * (t + correction - h_hi) > node_margin, (v, p)
    margin = node_margin - Q(16, 8 * mesh ** 2)
    assert margin > 0
    print(f"exact: {31*mesh//100} intervals per group; continuous margin > {margin}")


def special():
    q = Q(".298")
    assert (5 - ALPHA / 2) * Q(".19") < START
    assert Q(".711") - Q(".19") / (2 * Q("1.19")) < START
    assert q * START + nonlinear_cost(ALPHA, q)[1] < Q(".437")
    v = Q(".1125")
    assert exponential_bounds(Q("2.8779"))[1] < 2 / v < exponential_bounds(Q("2.9"))[0]
    (_, slope_lo), (h_hi, slope_hi) = h_and_slope(v, P_MAX)
    assert h_hi < Q("3.2967") and Q("1.297") < slope_lo <= slope_hi < 1 + q
    assert (1 + q) * Q("2.8779") - Q("3.2967") - Q(".001") * Q(".60") > Q(".437")
    print("exact: r=10, p <= 5.87 supporting line")


def negative_price():
    assert START + M / (2 * CURVATURE) > 1
    assert 3 * Q(".6931") - 1 > (1 + Q(".6932")) * M
    assert minus_log_one_minus(Q(".4"))[1] + D * 2 / 3 < START
    for j in range(2, 12):
        left, right = Q(j, 20), Q(j + 1, 20)
        extra = min(Q(".6932"), D * (1 - left) / left)
        argument = minus_log_one_minus(1 - left)[1] + extra
        charge = (1 + extra) * min(M, CURVATURE * max(0, argument - START))
        reserve = right - 1 + minus_log_one_minus(1 - right)[0]
        assert reserve - charge > Q(".025")
    print("exact: exponential budget and 10 closed tangential-derivative intervals")


def certify(refine):
    constants()
    negative_price()
    long_lines(100 * (2 ** refine))
    for r, alpha, *bounds in CONTACTS:
        contact(r, alpha, *map(Q, bounds))
    special()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=range(4), default=0)
    certify(parser.parse_args().refine)
