"""Rational certification of the 3D, three-cycle sufficient power range.

No floats, third-party packages, or sampling of the continuum.  The bad power
violates the scalar inequality, not necessarily the geometric theorem.
Run with Python 3.10+: python -B power_range.py
"""

from fractions import Fraction as Q
from math import comb, lcm


GOOD = Q("10.9369967696")
BAD = Q("10.9369967697")
WITNESS = Q("0.17943086")
TERMS = 24


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def multiply(left, right):
    result = [Q(0)] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            result[i+j] += x*y
    return result


def power_series(p, lower):
    """Bound (1-x)^p from below or above for 0 <= x <= 1/2."""
    fraction = p - 10
    require(0 < fraction < 1, "exponent must be between 10 and 11")
    coefficients = [Q(1)]
    for k in range(1, TERMS+2):
        coefficients.append(coefficients[-1]*(k-1-fraction)/k)
    # The terms after the constant are negative, consecutive absolute
    # values decrease by a factor at most 1/2 on the full interval.
    if lower:
        coefficients[-1] *= 2
    else:
        coefficients.pop()
    return multiply([(-1)**j * comb(10, j) for j in range(11)], coefficients)


def comparison(p, lower_power):
    # 8 - [3x + r(1-x)(1-(1-x)^p)]^2 / x.
    power = power_series(p, lower_power)
    positive = [-c for c in power]
    positive[0] += 1
    bracket = [(1-1/p)*v for v in multiply(positive, [1, -1])]
    bracket[1] += 3
    require(bracket[0] == 0, "zero constant term required")
    square = multiply(bracket, bracket)
    result = [-v for v in square[1:]]
    result[0] += 8
    return result


def integer_bernstein(poly):
    """Positive common scaling of Bernstein coefficients of poly(t/2)."""
    degree = len(poly)-1
    transformed = [x / (2**j * comb(degree, j)) for j, x in enumerate(poly)]
    denominator = lcm(*(x.denominator for x in transformed))
    integers = [x.numerator*(denominator//x.denominator) for x in transformed]
    return [sum(integers[j]*comb(i, j) for j in range(i+1))
            for i in range(degree+1)]


def halve(coefficients):
    """Exact midpoint de Casteljau, with common factor 2^degree."""
    row = coefficients
    left, right = [], []
    while row:
        left.append(row[0] << (len(row)-1))
        right.append(row[-1] << (len(row)-1))
        row = [u+v for u, v in zip(row, row[1:])]
    return left, right[::-1]


def verify():
    lower = comparison(GOOD, True)
    stack = [(integer_bernstein(lower), 0)]
    leaves, max_depth = 0, 0
    while stack:
        coefficients, depth = stack.pop()
        if min(coefficients) > 0:
            leaves += 1
            max_depth = max(max_depth, depth)
        else:
            require(depth < 48, "subdivision did not certify positivity")
            stack.extend((piece, depth+1) for piece in halve(coefficients))
    require(0 < WITNESS < Q(1, 2), "witness outside the interval")
    value = Q(0)
    for coefficient in reversed(comparison(BAD, False)):
        value = value*WITNESS + coefficient
    require(value < 0, "upper bound is not negative at witness")
    print("PASS: sufficient endpoint =", GOOD)
    print("strictly positive Bernstein cover:",
          "degree", len(lower)-1, "leaves", leaves, "maximum depth", max_depth)
    print("negative comparison at p =", BAD, "and alpha =", WITNESS)
    print("This is a threshold for the scalar test, not a geometric counterexample.")


if __name__ == "__main__":
    verify()
