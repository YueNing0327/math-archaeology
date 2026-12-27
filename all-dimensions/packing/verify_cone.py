"""Outward rational interval certificate for cone.md.  No third-party modules."""
from fractions import Fraction as F
from math import isqrt


SCALE = 10**12


def omega_upper(value):
    return F(17, 19) * (1 - 2 * (1 - value)**10 / (2 - value))


def ratio_upper(value):
    """Decreasing upper bound for T(value) / value, including the zero limit."""
    if not value:
        return F(17, 2)
    return (1 - value) * omega_upper(value) / value


def inverse_sqrt_lower(value):
    return F(isqrt((SCALE**2 * value.denominator) // value.numerator), SCALE)


def check_interval(name, left, right, certificate):
    boxes = [(F(left), F(right), 0)]
    passed = depth = 0
    while boxes:
        low, high, level = boxes.pop()
        if certificate(low, high):
            passed += 1
            depth = max(depth, level)
            continue
        if level >= 42:
            raise ArithmeticError((name, low, high))
        middle = (low + high) / 2
        boxes.extend(((low, middle, level + 1), (middle, high, level + 1)))
    print(f"{name}: {passed} closed intervals, maximum depth {depth}")


def check_tangents():
    # Upper bound F in cone.md.  Bound its logarithm by the positive atanh
    # series and a geometric tail; F' is rational at the chosen points.
    for point, intercept, slope in (
        (F("2.4"), F("2.4"), F(".4")),
        (F(13), F(4), F(".07")),
    ):
        z = 1 / (1 + point)
        ratio = point / (2 + point)
        logarithm = 2 * (sum(ratio**j / j for j in range(1, 100, 2))
                         + ratio**101 / (101 * (1 - ratio**2)))
        value = F(17, 19) * (logarithm + sum((1 - z**j) / j for j in range(1, 9))
                             + (1 - z**8) / 16)
        derivative = F(17, 19) * ((1 - z**9) / point + z**9 / 2)
        assert value - derivative * point <= intercept and derivative <= slope

    # omega'(1/5) >= 1 at p=19/2. Tangent to T at 3/20.
    assert 17**2 * F(".8")**17 >= 4
    point = F(".15")
    gamma = F(17, 19)
    lower, upper = F("1.10"), F("1.16")
    squared = F(21, 2)**2 * (1 - point)**19
    assert (lower / gamma + 1)**2 <= squared <= (upper / gamma + 1)**2
    assert (1 - point) * omega_upper(point) - point * lower <= F(".44")


def check_constants():
    gamma = F(17, 19)
    # Credit of the two branches for the z,w plane.
    for cost in (F(".5") * F("1.62"), F(".85") * F(".81") * F("1.62")):
        assert (4 - cost)**2 >= 8
    assert (2 + F(".5") * F("1.62"))**2 <= 8
    assert (F(".85") * gamma * F(".62"))**2 <= 4 * F(".414")**2 * F(".38")
    assert F("1.414")**2 < 2
    # Internal column credit in the y,z plane, including r >= 0.38.
    assert F(".316")**2 <= F(".1") <= F(".317")**2
    assert F("8.5") * (F(".317") + F(".1")) <= 4
    assert 2 * F(".316") / F("1.316") >= gamma / 2
    assert F(".616")**2 <= F(".38")
    assert 2 * F(".616") / F("1.616") - F(".15") * gamma >= F(".6")
    # Signs and quadratic endpoints at the projection cutoffs.
    assert F(".225") * F("2.1")**2 <= 1
    assert F(".32") * (F("3.435") - F(".4"))**2 <= 4
    assert F(".32") * F("3.035")**2 <= 4
    assert F(".5") * (F("4.035") - F("1.4"))**2 <= 4
    # High y columns, and low-column external gaps.
    assert F("1.415")**2 > 2
    assert F("1.19")**2 >= F("2.415")**2 * F(".2")
    for value in (F(".2"), F(".38")):
        assert 4 * value >= (gamma * (1 - value) / 2 + F("2.415") * value)**2
    assert F(".616") / F("1.616") >= F(".15") * gamma
    assert 10 * F(".8")**9 >= 1
    # Large projection endpoint.
    assert F(".78") * F("1.14")**2 >= 1
    assert F(".78")**2 * (2 - F(".14")**2) - F(".72") >= F(".48")
    assert F(".6") * F(".14") + F(".18") <= F(".27")
    assert F(".6")**2 * (1 / F(".48") + 1 / F(".13")) <= 4


def projection_certificate(low, high):
    lower = inverse_sqrt_lower(high)
    upper = inverse_sqrt_lower(low) + F(1, SCALE)
    if high <= F(".5"):
        good_upper = max(0, F("2.1") - lower)**2
        good_lower = max(0, F("2.1") - upper)**2
        if high <= F(".32"):
            bad_upper = F(".44") + F(".2") * max(0, F("4.16") - 2 * lower)
        else:
            bad_upper = F(".6") + max(0, F("1.72") - lower)**2
        return low**2 >= high * good_upper + max(0, bad_upper - good_lower)**2 / 4
    surcharge = (F(".6") * (upper - 1) + F(".18"))**2 / 4
    external = F(".18") * max(0, F(".895") - low)**2
    return low**2 >= high * (2 - lower)**2 + surcharge + external


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that every exact comparison is checked.")
    check_tangents()
    check_constants()
    check_interval("T/sqrt", 0, 1, lambda a, b: b * ratio_upper(a)**2 <= F("1.62")**2)
    check_interval("omega-gap", 0, 1, lambda a, b: omega_upper(b) - a <= F(".60"))
    check_interval("short line", 0, ".2", lambda a, b: b * (ratio_upper(a) + F("3.035"))**3 <= 54)
    check_interval("long line", ".2", 1, lambda a, b: (
        F(".6") + F("3.435") * b - a * a)**3 <= 54 * a * a)
    for low, high in ((".225", ".32"), (".32", ".5"), (".5", ".78")):
        check_interval(f"L in [{low}, {high}]", low, high, projection_certificate)


if __name__ == "__main__":
    main()
