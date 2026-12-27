"""Rational certificates for seven-normal.md (normal and cycle prices only)."""
from argparse import ArgumentParser
from fractions import Fraction as Q

from verify_fifteen_normal import exponential_bounds, gap_and_slope, h_and_slope


M, D, LAMBDA = Q(".776"), Q(1, 6), Q("3.32")
P_LO, P_HI = Q("7.140"), Q("7.141")
Q_LO, Q_HI = Q(".7744"), Q(".7748")
T_LO, T_HI = Q(".2844"), Q(".2845")


def log_one_plus(a):
    """Alternating series through degrees 64 and 65, at 0 < a < 1."""
    assert 0 < a < 1
    lo = sum((-1) ** (j - 1) * a ** j / j for j in range(1, 65))
    return lo, lo + a ** 65 / 65


def shift(a):
    return tuple(5 * ((1 + a) * z - a) / a - LAMBDA * a / 2
                 for z in log_one_plus(a))


def constants():
    assert exponential_bounds(Q(".6931"))[1] < 2 < exponential_bounds(Q(".6932"))[0]
    assert Q(".19") < D / (Q(".6932") + D) < D / (Q(".6931") + D) < Q(".2")
    assert exponential_bounds(Q("2.34"))[0] > 2 + 12 * Q(".6932")
    assert 0 < Q_LO < Q_HI < Q(".775") < M < 1
    assert Q("7.14") <= P_LO < P_HI < Q("7.25")
    # The older cutoff at v=1/2 no longer works with gamma_{7.141}.
    assert exponential_bounds(Q(".5"))[1] < Q(5, 3)
    assert 1 - 1 / P_HI < Q(3, 4) + D
    assert (Q("2.34") - T_LO) / LAMBDA < Q_LO
    assert D < Q(".19") and LAMBDA < 4
    assert (4 / LAMBDA - 1) / Q(".19") + (P_HI ** 2 - 1) * Q(".81") ** 6 < 16
    # Concavity of h_p(2 exp(-u)) by a two-panel trapezoidal upper bound.
    assert Q(5, 4) ** 25 < Q("4.1") ** 4
    assert Q(9, 8) ** 25 < Q("2.1") ** 4
    assert Q("4.1") + 2 * Q("2.1") < 3 + 4 * P_LO / 5
    # The actual two-branch rectangle cost joins with derivative 2.
    assert Q(2) ** (1 - 5) == Q(1, 16) and 2 * 16 == 2 ** 5 and 4 * 16 == 2 ** 6
    assert 6 * (2 - 1) - 1 == 5 * (2 - 1) and Q(2, 6) > Q(1, 5)
    print("exact: long-line curvature, two-panel concavity and rectangle join")


def dual():
    a = Q(".775")
    derivative = 5 * log_one_plus(a)[0] - LAMBDA * a
    assert (derivative - shift(a)[1]) / a > Q(".014")
    assert T_LO < shift(Q_LO)[0] and shift(a)[1] < T_HI
    print("exact: increasing dual shift through .775, .2844 < t0 < .2845")


def long_lines(mesh):
    assert mesh % 100 == 0
    margin = Q(".00030")
    for j in range(19 * mesh // 100, 60 * mesh // 100 + 1):
        v = Q(j, mesh)
        t = D * (1 - v) / v + sum((1 - v) ** i / i for i in range(1, 65))
        price = t + max(0, t - T_HI) ** 2 / (2 * LAMBDA)
        h_hi = h_and_slope(v, P_HI)[1][0]
        assert v * (price - h_hi) > margin, v
    lower = margin - Q(16, 8 * mesh ** 2)
    assert lower > 0
    print(f"exact: {41*mesh//100} long-line intervals; continuous margin > {lower}")


def contact():
    v_lo, v_hi = Q(".1136"), Q(".1137")
    assert Q(1, 16) < v_lo < v_hi < Q(".19")
    gap, slope = gap_and_slope(5, v_lo, P_LO)
    assert gap[0] > Q(".00022")
    assert -Q(".0006") < slope[0] <= slope[1] < Q(".0006")
    assert Q(".00022") - 5 * Q(".0006") ** 2 / 2 > 0
    gap, slope = gap_and_slope(5, v_lo, P_HI)
    assert gap[1] < -Q(".00020") and slope[0] > Q(".00019")
    assert gap_and_slope(5, v_hi, P_LO)[1][1] < -Q(".00056")
    assert (1 + Q_LO) ** 5 < 2 / v_hi < 2 / v_lo < (1 + Q_HI) ** 5
    print("exact: 7.140 < R_7 < 7.141, .1136 < v_* < .1137, .7744 < q < .7748")


def irregular_chord():
    assert exponential_bounds(Q(1))[1] < 3 and (1 + 3 * D) ** 2 < LAMBDA
    assert min(Q_LO, (1 - T_HI) / LAMBDA) > Q(".2")
    assert 1 + Q(".6932") + D < Q("1.86")
    assert Q("1.86") ** 2 / LAMBDA < Q("1.2")
    print("exact: irregular-chord curvature on both sides of xi=1")


def certify(refine):
    constants()
    dual()
    long_lines(200 * 2 ** refine)
    contact()
    irregular_chord()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=range(4), default=0)
    certify(parser.parse_args().refine)
