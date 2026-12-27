"""Local normal price: exact constants, then separate floating-point checks."""

from fractions import Fraction as F
from itertools import product
from math import expm1, fsum, log
from random import Random


def exponential_upper(value):
    """Positive Taylor series plus a geometric bound starting at term 25."""
    term = total = F(1)
    for order in range(1, 25):
        term *= value / order
        total += term
    return total + term * value / (25 - value)


def certify_constants():
    for m, p, v, y in (
        (303, F(51, 10), F(11, 100), F(29144, 10000)),
        (8000, F(1269, 250), F(10949, 100000), F(29056, 10000)),
    ):
        gamma = 1 - 1 / p
        bound = 1 - y * v / (gamma * (1 - v))
        assert bound > 0 and (1 - v) ** p.numerator < bound ** p.denominator
        assert (1 + y / (m - 1)) ** (m - 1) > 2 / v
        print(f"exact: R_{m+1} < {p}")
    gamma = F(41, 51)
    v = F(1, 32)
    switch = F(23, 10)
    cutoff = F(39, 10)
    bound = 1 - cutoff * v / (gamma * (1 - v))
    assert 0 < bound and (1 - v) ** 51 > bound ** 10
    assert exponential_upper(F(41, 10)) < 64
    assert exponential_upper(switch) < 10
    assert exponential_upper(F(2, 3)) < 2
    # log 2 < 5/6 follows from exp(5/6) > 2.
    assert 1 + F(5, 6) + F(5, 6) ** 2 / 2 > 2
    # Each ratio m/(m-a) appearing on the left is decreasing in m.
    # The r=301 case freezes the scale at 303 in physical dimension 303.
    for m, r in ((303, 302), (303, 301)):
        assert m * cutoff <= 4 * r
        assert m * cutoff ** 2 / (2 * (r - cutoff)) < 8
        assert m * switch ** 2 / (2 * (r - cutoff)) < 2 * (switch - 1) ** 2
        assert F(4 * m, m - 4) < 5
        assert m * cutoff / (r - cutoff) < 6
        assert m / (r - cutoff) < 4
        assert 4 * (switch - 1) <= 6 and 4 * 4 < m
    print("exact: rational bounds certified for m >= 303 and scale 303 with r=301")


def positive(u, m):
    if u <= 0:
        return 0.
    t = min(u, 4 / m)
    return expm1(t) - t + (u - t) * expm1(t)


def negative(t, m):
    if t <= 1:
        return 0.
    q = min(t, 3.9) / (m - 1)
    return min(2 * (t - 1) ** 2 / m, (m - 1) * (expm1(q) - q))


def check_lines(m=303, resolution=13):
    # Here p=5.1 is slightly larger than R_304; only a finite-grid check.
    # Integrate the individual price minima exactly in s up to roundoff.
    p = 5.1
    gamma = 1 - 1 / p
    count = 0
    for bits in product((0, 1), repeat=resolution):
        volume = sum(bits) / resolution
        if not volume:
            continue
        candidates = []
        envelope = []
        hits = 0
        for index in range(resolution + 1):
            deleted = volume - hits / resolution
            filled = (index - hits) / resolution
            candidates.append(log(2) * deleted + filled / 6)
            # affine price as function of q=1-s: filled + q*(volume-prefix).
            slope = volume - index / resolution
            start = 0.
            while envelope:
                previous_start, previous_base, previous_slope = envelope[-1]
                start = (filled - previous_base) / (previous_slope - slope)
                if start > previous_start:
                    break
                envelope.pop()
            if start < 1.:
                envelope.append((start, filled, slope))
            if index < resolution:
                hits += bits[index]
        integral = 0.
        end = 1.
        for start, base, slope in reversed(envelope):
            integral += gamma * (
                (p + 1) * base * (end ** p - start ** p)
                + p * slope * (end ** (p + 1) - start ** (p + 1))
            )
            end = start
        assert abs(end) < 1e-12 and integral >= -1e-12
        t = -log(volume) + min(candidates) / volume
        assert integral <= volume * (t + negative(t, m)) + 1e-12
        count += 1
    print(f"sample only: {count} nonempty binary lines (p=5.1, m={m})")


def check_cycles():
    random = Random(6050749)
    count = 0
    for m in (303, 304, 500, 8000):
        # A single nonzero descent with a full-length, equally spaced return.
        for index in range(231, 390):
            t = index / 100
            assert abs((m - 1) * positive(t / (m - 1), m) - negative(t, m)) < 1e-12
            count += 1
        for index in range(200):
            internal = index % 2 == 0
            length = random.randint(2, m if internal else m + 1)
            logs = [-random.uniform(0., 10.) for _ in range(length)]
            if not internal:
                logs[0] = 0.
            prices = []
            for edge, start in enumerate(logs):
                u = logs[(edge + 1) % length] - start
                if not internal and edge == 0:
                    prices.append(-1 + u - negative(-u, m))
                elif not internal and edge == length - 1:
                    prices.append(1 + 2 * expm1(u))
                else:
                    prices.append(u + positive(u, m) - negative(-u, m))
            assert fsum(prices) >= -1e-11
            count += 1
        # Many equal descents and one ascent force a nonvanishing cap.
        assert min(8., positive(3 * (m - 1), m)) >= (m - 1) * negative(3, m)
        count += 1
    print(f"sample only: {count} cycle and equality checks")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    certify_constants()
    check_lines()
    check_cycles()
