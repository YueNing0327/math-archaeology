"""Exact rational witnesses for lower-second.md, no third-party imports."""

from fractions import Fraction as Q


# P, beta centre, strict upper bound.  Its predecessor at 1e-9 is a
# strict lower bound, witnessed by the two shifted intervals in the text.
WITNESSES = """
5      0.18693482  0.668811237
5.075  0.18313252  0.677020163
5.08   0.18288377  0.677565979
5.09   0.18238802  0.678657078
5.1    0.18189458  0.679747466
5.125  0.18067100  0.682470342
5.15   0.17946154  0.685188836
5.175  0.17826596  0.687902992
5.2    0.17708407  0.690612852
5.25   0.17476041  0.696019854
5.3    0.17248890  0.701410172
5.35   0.17026788  0.706784125
5.4    0.16809582  0.712142023
5.45   0.16597122  0.717484163
5.5    0.16389263  0.722810837
5.6    0.15986800  0.733418899
5.63   0.15869385  0.736589796
5.7    0.15601148  0.743968356
5.8    0.15231340  0.754461227
5.9    0.14876475  0.764899417
6      0.14535720  0.775284724
6.5    0.13018224  0.826474388
7      0.11756950  0.876562380
8      0.09790207  0.973971894
9      0.08336335  1.068343899
10     0.07224414  1.160239369
"""


def atanh_twice_bounds(z, terms=19):
    """Bound 2 atanh(z) using a positive series with a geometric tail."""
    assert 0 <= z <= Q(1, 3)
    low = 2 * sum(z**j / j for j in range(1, 2 * terms, 2))
    order = 2 * terms + 1
    return low, low + 2 * z**order / (order * (1 - z*z))


LOG_TWO_LOW, LOG_TWO_HIGH = atanh_twice_bounds(Q(1, 3))


def negative_log_bounds(x):
    assert 0 < x <= 1
    doublings = 0
    while x < Q(1, 2):
        x *= 2
        doublings += 1
    low, high = atanh_twice_bounds((1 - x) / (1 + x))
    return low + doublings * LOG_TWO_LOW, high + doublings * LOG_TWO_HIGH


def power_bounds(base, exponent):
    """Enclose base**exponent by integer comparisons after clearing roots."""
    assert 0 < base < 1 and exponent > 0
    scale = 10**20
    numerator, denominator = exponent.as_integer_ratio()
    left = base.denominator**numerator
    right = base.numerator**numerator * scale**denominator
    low, high = 0, scale
    while high - low > 1:
        mid = (low + high) // 2
        if mid**denominator * left <= right:
            low = mid
        else:
            high = mid
    assert low**denominator * left <= right < high**denominator * left
    return Q(low, scale), Q(high, scale)


def value_and_derivatives(p, beta, upper):
    """F=C*(-beta log beta)-m_p(beta)/2.  Return directed bounds."""
    gamma = (p - 1) / p
    complement = 1 - beta
    power_low, power_high = power_bounds(complement, p - 1)
    log_low, log_high = negative_log_bounds(beta)
    m_low = gamma * complement * (1 - complement * power_high)
    m_high = gamma * complement * (1 - complement * power_low)
    value_low = upper * beta * log_low - m_high/2
    slope_low = (upper * (log_low - 1)
                 - gamma * ((p + 1) * complement * power_high - 1)/2)
    slope_high = (upper * (log_high - 1)
                  - gamma * ((p + 1) * complement * power_low - 1)/2)
    curvature_low = (p - 1) * (p + 1) * power_low/2 - upper/beta
    ratio_low = m_low / (2 * beta * log_high)
    return value_low, slope_low, slope_high, curvature_low, ratio_low


def certify(p, centre, upper):
    """Check one global upper bound and its matching strict lower bound."""
    assert p >= 5 and upper > 0
    lower = upper - Q(1, 10**9)
    assert lower > (p - 1)/(12 * LOG_TWO_LOW)
    radius = Q(1, 10**8)
    left, right = centre - radius, centre + radius
    assert 0 < left < right < 1
    value, slope_low, slope_high, curvature, _ = value_and_derivatives(p, left, upper)
    assert curvature > 0 and slope_high < 0
    assert value + (right - left) * slope_low > 0
    _, slope, _, curvature, _ = value_and_derivatives(p, right, upper)
    assert curvature > 0 and slope > 0
    assert value_and_derivatives(p, centre, upper)[-1] > lower


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    assert Q(69, 100) < LOG_TWO_LOW < LOG_TWO_HIGH < Q(7, 10)
    assert 1/(1 + 6 * LOG_TWO_LOW) < Q(1, 5) * (1 - Q(1, 5)**5)
    assert 6 * LOG_TWO_HIGH/5 < Q(21, 25)
    assert Q(16, 25) > Q(5, 8)
    rows = WITNESSES.strip().splitlines()
    for row in rows:
        p, centre, upper = row.split()
        certify(Q(p), Q(centre), Q(upper))
        print(f"P={p:5}   C_H < {upper}   (gap < 1e-9)")
    print(f"Verified {len(rows)} continuous bounds and matching lower examples.")


if __name__ == "__main__":
    main()
