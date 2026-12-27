"""Exact, standard-library certificate for lower-normal.md.

The grid controls the continuum by a uniform second-derivative bound.
No root finding, floating point, or estimates of the contact location.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q


M = Q(".213")
K = Q(".115")
START = Q(".45")
P_MAX = Q("5.63")
V_STAR = Q(".112")
MIN_R = 15
WITNESSES = (
    # r_min, r_max (None = infinity), upper bound on p, witness y
    (15, 17, "5.63", "3.200"),
    (18, 22, "5.53", "3.148"),
    (23, 31, "5.43", "3.093"),
    (32, 51, "5.33", "3.038"),
    (52, 120, "5.23", "2.984"),
    (121, None, "5.15", "2.939"),
)


def exponential_bounds(x):
    """Taylor sum through degree 20, then a geometric tail."""
    assert 0 <= x < 21
    total = term = Q(1)
    for order in range(1, 21):
        term *= x / order
        total += term
    return total, total + term * x / (21 - x)


def check_shape():
    assert exponential_bounds(Q(2, 3))[1] < 2
    assert exponential_bounds(Q(".6932"))[0] > 2
    assert 1 + Q(".6932") + Q(1, 6) < Q("1.86")
    assert Q(1) / (1 + 6 * Q(".6932")) > Q(".19")
    assert exponential_bounds(Q("2.3"))[1] < 10
    assert (1 + M) ** 14 > 2 + 12 * Q(".6932")
    assert (1 + M) / 14 < K
    assert 1 - Q("1.86") ** 2 * K - Q("2.72") * M == Q(".022786")
    switch = Q("2.3")
    assert M * (switch - START) - M ** 2 / (2 * K) > (
        switch ** 2 / (2 * (MIN_R - switch / 3))
    )
    assert 1 - 1 / P_MAX < Q(2, 3) + Q(1, 6)
    assert 1 + 1 / (6 * Q(".19")) < 2 and 4 * K < 1
    assert (P_MAX ** 2 - 1) * (1 - Q(".19")) ** 4 < 14
    print("shape, switch and supermodularity constants: exact")


def power_exceeds(x, p, target):
    """Certify x**p > target by comparing integer powers."""
    assert x > 0 and p > 0
    return target <= 0 or x ** p.numerator > target ** p.denominator


def check_short_lines():
    p, v = P_MAX, V_STAR
    gamma = 1 - 1 / p
    assert 2 <= p <= 6 and Q(".8") ** 5 * (1 + 2 * p / 5) > 1
    assert 2 < v * (1 + M) ** MIN_R
    assert exponential_bounds(Q("2.88"))[1] < 2 / v
    assert exponential_bounds(Q("2.90"))[0] > 2 / v
    # At v=.112, the slope of h_p(2 exp(-t)) is strictly between 1.20 and 1+M.
    lower = (1 - v * (1 + M) / gamma) / (1 + p * v)
    upper = (1 - v * Q("1.20") / gamma) / (1 + p * v)
    assert power_exceeds(1 - v, p, lower)
    assert upper > 0 and (1 - v) ** p.numerator < upper ** p.denominator
    assert power_exceeds(1 - v, p, 1 - Q("3.18") * v / (gamma * (1 - v)))
    # r=14: one affine minorant of both prices handles the entire short branch.
    assert M * START + M ** 2 / (2 * K) < Q(".298")
    assert exponential_bounds(Q(".1931"))[0] > 1 + M
    assert 14 * ((1 + M) * Q(".1931") - M) < Q(".298")
    assert Q("3.18") - (1 + M) * Q("2.88") + Q(".013") * Q(".60") < -Q(".298")
    print("short lines: r >= 15 and the separate r=14, p <= 5.63 bound certified")


def check_witness(r, p, y):
    v = Q(".11")
    gamma = 1 - 1 / p
    assert (1 + y / r) ** r > 2 / v
    z = 1 - y * v / (gamma * (1 - v))
    assert z > 0 and (1 - v) ** p.numerator < z ** p.denominator


def lower_t(v):
    """Lower bound on -log(v) + (1-v)/(6v) by the positive log series."""
    term = Q(1)
    total = (1 - v) / (6 * v)
    for order in range(1, 65):
        term *= 1 - v
        total += term / order
    # Round down only to keep integer exponents in the comparisons small.
    scale = 10 ** 10
    return Q((total * scale) // 1, scale)


def shoulder(t):
    z = max(0, t - START)
    a = min(M, K * z)
    return a * z - a ** 2 / (2 * K)


def certify(refine):
    check_shape()
    check_short_lines()
    mesh = 100 * (2 ** refine)
    grid = [Q(i, mesh) for i in range(19 * mesh // 100, mesh // 2 + 1)]
    assert grid[0] == Q(".19") and grid[-1] == Q(".50")
    values = [(v, lower_t(v)) for v in grid]
    node_margin = Q(".00075")
    margin = node_margin - Q(14, 8 * mesh ** 2)
    assert margin > 0
    expected = MIN_R
    for first, last, exponent, witness in WITNESSES:
        assert first == expected and (last is None or first <= last)
        expected = last + 1 if last is not None else None
        reciprocal = Q(1, last) if last is not None else Q(0)
        p = Q(exponent)
        assert 5 <= p <= P_MAX and (first != MIN_R or p == P_MAX)
        check_witness(first, p, Q(witness))
        gamma = 1 - 1 / p
        for v, t in values:
            extra = min(shoulder(t), t ** 2 * reciprocal / 2)
            z = 1 - (v * (t + extra) - node_margin) / (gamma * (1 - v))
            assert power_exceeds(1 - v, p, z), (v, first, p)
        print(f"r = {first}..{last or 'infinity'}: p < {p}, "
              f"both long-line bounds certified on {len(grid)-1} intervals")
    assert expected is None
    print(f"continuous margin in v*(H-h) on [theta, 1/2] > {margin}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=range(4), default=0)
    certify(parser.parse_args().refine)
