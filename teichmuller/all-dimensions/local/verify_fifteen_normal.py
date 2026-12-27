"""Rational certificate for fifteen-normal.md; Python standard library only.

The two algebraic derivative tests isolate each contact without needing its
numerical value.  The long-line mesh certifies the continuum by the upper
bound 14 on the second derivative, not by sampling alone.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q


M, K = Q(".249"), Q(".093")
P_MAX = Q("5.73")
CONTACTS = (
    # r, P_low, P_high, q_low, q_high, t0_low, t0_high
    (13, "5.72", "5.725", ".247", ".248", ".159", ".160"),
    (14, "5.67", "5.675", ".227", ".229", ".260", ".262"),
)


def log_one_plus(x):
    """Alternating series: even and odd partial sums bracket the logarithm."""
    assert 0 < x < 1
    total = sum((-1) ** (i - 1) * x ** i / i for i in range(1, 17))
    return total, total + x ** 17 / 17


def exponential_bounds(x):
    assert 0 <= x < 21
    total = term = Q(1)
    for order in range(1, 21):
        term *= x / order
        total += term
    return total, total + term * x / (21 - x)


def power_bounds(x, p):
    """Adjacent multiples of 10**(-10) enclosing x**p, compared as integers."""
    assert x > 0 and p > 0
    scale = 10 ** 10
    a, b = p.numerator, p.denominator
    target = x.numerator ** a * scale ** b // x.denominator ** a
    left, right = 0, 2 * scale
    assert right ** b > target
    while right > left + 1:
        mid = (left + right) // 2
        if mid ** b <= target:
            left = mid
        else:
            right = mid
    assert left ** b <= target < right ** b
    return Q(left, scale), Q(right, scale)


def h_and_slope(v, p):
    x = 1 - v
    gamma = 1 - 1 / p
    def evaluate(xp):
        h = gamma * x * (1 - xp) / v
        slope = gamma * (1 - (1 + p * v) * xp) / v
        return h, slope
    low, high = power_bounds(x, p)
    return evaluate(high), evaluate(low)


def gap_and_slope(r, v, p):
    low, high = power_bounds(2 / v, Q(1, r))
    (h_low, slope_low), (h_high, slope_high) = h_and_slope(v, p)
    return ((r * (low - 1) - h_high, r * (high - 1) - h_low),
            (low - slope_high, high - slope_low))


def dual_shift(r, q):
    return tuple(r * ((1 + q) * u - q) / q - q / (2 * K)
                 for u in log_one_plus(q))


def constants():
    assert exponential_bounds(Q(2, 3))[1] < 2 < exponential_bounds(Q(".6932"))[0]
    assert exponential_bounds(Q("2.3"))[1] < 10
    assert exponential_bounds(Q("2.34"))[0] > 2 + 12 * Q(".6932")
    assert 1 + Q(".6932") + Q(1, 6) < Q("1.86")
    assert 1 / (1 + 6 * Q(".6932")) > Q(".19")
    assert 1 - Q("1.86") ** 2 * K - Q("2.72") * M == Q(".0009772")
    assert 4 * K < 1 and 1 + 1 / (6 * Q(".19")) < 2
    assert Q("2.34") * K < Q(".227")
    assert 1 - 1 / P_MAX < Q(2, 3) + Q(1, 6)
    assert (P_MAX ** 2 - 1) * Q(".81") ** 4 < 14
    assert 1 < Q(".8") ** 5 * (1 + 2 * Q("5.67") / 5)
    assert Q(2) ** (1 - 13) < Q(".1124") < Q(".19") and 13 * Q(2, 3) > P_MAX - 1
    assert 13 * (M - log_one_plus(M)[1]) / M ** 2 - 1 / (2 * K) > Q(".21")
    print("exact: shape, supermodularity, concavity and dual monotonicity")


def contact(r, p_lo, p_hi, q_lo, q_hi, t_lo, t_hi):
    assert 13 <= r <= 14 and Q("5.67") <= p_lo < p_hi <= P_MAX
    assert Q(".227") <= q_lo < q_hi <= M
    assert Q(".12") < t_lo < dual_shift(r, q_lo)[0]
    assert dual_shift(r, q_hi)[1] < t_hi
    v = Q(".113")
    gap, slope = gap_and_slope(r, v, p_lo)
    assert gap[0] > Q(".0002")
    assert -Q(".002") < slope[0] <= slope[1] < Q(".002")
    assert Q(".0002") - r * Q(".002") ** 2 / 2 > 0
    assert gap_and_slope(r, v, p_hi)[0][1] < -Q(".001")
    v_lo, v_hi = Q(".1124"), Q(".1132")
    assert gap_and_slope(r, v_lo, p_hi)[1][0] > Q(".001")
    assert gap_and_slope(r, v_hi, p_lo)[1][1] < -Q(".001")
    assert (1 + q_lo) ** r < 2 / v_hi < 2 / v_lo < (1 + q_hi) ** r
    print(f"exact: r={r} contact bracket, slope and dual shift")


def special():
    # r=12: no contact assumption; use a supporting line for the concave h.
    assert 6 - 1 / (2 * K) < Q(".624") and 2 - M > Q("1.75")
    assert Q(".624") ** 2 / (4 * Q("1.75")) < Q(".12")
    v = Q(".1125")
    assert exponential_bounds(Q("2.877"))[1] < 2 / v < exponential_bounds(Q("2.9"))[0]
    (_, slope_lo), (h_hi, slope_hi) = h_and_slope(v, P_MAX)
    assert h_hi < Q("3.226") and Q("1.247") < slope_lo <= slope_hi < 1 + M
    assert M * Q(".12") + M ** 2 / (2 * K) < Q(".364")
    assert (1 + M) * Q("2.877") - Q("3.226") - Q(".002") * Q(".60") > Q(".364")
    print("exact: r=12 special tangent and dual inequality")


def long_lines(mesh):
    groups = ((P_MAX, Q(".16")), (Q("5.675"), Q(".262")))
    for r, _, upper_p, _, _, _, upper_t in CONTACTS:
        p, shift = groups[r - 13]
        assert Q(upper_p) <= p and Q(upper_t) <= shift
    assert all(5 <= p <= P_MAX for p, _ in groups)
    assert mesh % 100 == 0
    node_margin = Q(".0018")
    for j in range(19 * mesh // 100, mesh // 2 + 1):
        v = Q(j, mesh)
        t = (1 - v) / (6 * v) + sum((1 - v) ** i / i for i in range(1, 65))
        for p, shift in groups:
            h_hi = h_and_slope(v, p)[1][0]
            assert v * (t + K * max(0, t - shift) ** 2 / 2 - h_hi) > node_margin
    margin = node_margin - Q(14, 8 * mesh ** 2)
    assert margin > 0
    print(f"exact: {31*mesh//100} intervals per group; continuous margin > {margin}")


def certify(refine):
    constants()
    long_lines(100 * (2 ** refine))
    for r, *values in CONTACTS:
        contact(r, *map(Q, values))
    special()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=range(4), default=0)
    certify(parser.parse_args().refine)
