"""Certified bounds for the cube's weighted boundary/volume ratio (Python 3.10+).

No floats, external packages or stored samples. All intervals have rational
endpoints. This checks constants and comparison bodies, not the global theorem.
"""

import argparse
from fractions import Fraction
from math import isqrt


def ceiling(a, b):
    return -(-a // b)


def root_bounds(n, scale):
    squared = n * scale * scale
    low = isqrt(squared)
    return low, low + int(low * low != squared)


def euclidean(n, digits=12):
    """Return (lower, upper, order) for n E sqrt(1 + sum U_j**2)."""
    if n < 1 or digits < 1:
        raise ValueError("positive dimension and precision required")
    if n == 1:
        return Fraction(1), Fraction(1), 0
    scale = 10 ** (digits + 14)
    root_low, root_high = root_bounds(n, scale)
    tolerance = Fraction(1, 10 ** (digits + 2))
    # Row m encloses the moments of the sum of m independent (1 - U^2).
    moments_low = [[scale] for _ in range(n)]
    moments_high = [[scale] for _ in range(n)]
    coefficient_low = coefficient_high = scale // 2
    partial_low = partial_high = scale
    binomial = [1]
    power = 1
    # A guard against unresolved rounding for unusually large requests.
    for k in range(1, 6 * n * (digits + 14) + 1):
        binomial = [1] + [a+b for a, b in zip(binomial, binomial[1:])] + [1]
        one_low, one_high = moments_low[1], moments_high[1]
        one_low.append(2*k*one_low[-1] // (2*k+1))
        one_high.append(ceiling(2*k*one_high[-1], 2*k+1))
        left = [b*a for b, a in zip(binomial, one_low)]
        right = [b*a for b, a in zip(binomial, one_high)]
        for m in range(2, n):
            low = sum(a*b for a, b in zip(left, reversed(moments_low[m-1])))
            high = sum(a*b for a, b in zip(right, reversed(moments_high[m-1])))
            moments_low[m].append(low // scale)
            moments_high[m].append(ceiling(high, scale))
        power *= n
        term_low = coefficient_low * moments_low[-1][k] // (scale * power)
        term_high = ceiling(coefficient_high * moments_high[-1][k], scale * power)
        partial_low -= term_high
        partial_high -= term_low
        # The uncomputed positive terms sum to at most (n-1) times term k.
        residual_low = max(0, partial_low - (n-1)*term_high)
        lower = Fraction(n * root_low * residual_low, scale**2)
        upper = Fraction(n * root_high * partial_high, scale**2)
        if 0 <= upper - lower < tolerance:
            return lower, upper, k
        coefficient_low = (2*k-1)*coefficient_low // (2*k+2)
        coefficient_high = ceiling((2*k-1)*coefficient_high, 2*k+2)
    raise ArithmeticError("insufficient precision; no certificate")


def reference_values(digits):
    """Independent closed-form intervals for C_2, C_3, and pi."""
    scale = 10 ** (digits+14)
    terms = 4*(digits+14)  # even
    roots, hyperbolic = {}, {}
    for m in (2, 3):
        low, high = (Fraction(x, scale) for x in root_bounds(m, scale))
        roots[m] = low, high
        coefficients = [Fraction(1, (2*k+1)*m**k) for k in range(terms+1)]
        prefix = sum(coefficients[:-1])
        tail = coefficients[-1]*m/(m-1)
        hyperbolic[m] = prefix/high, (prefix+tail)/low  # atanh(1/sqrt(m))
        if m == 3:
            # Alternating series: atan(1/sqrt(3)) = pi/6.
            prefix = sum(coefficients[:terms:2]) - sum(coefficients[1:terms:2])
            sixth = prefix/high, (prefix+coefficients[-1])/low
    two = tuple(x+y for x, y in zip(roots[2], hyperbolic[2]))
    three = tuple(x+4*y-z for x, y, z in zip(roots[3], hyperbolic[3], reversed(sixth)))
    return {2: two, 3: three}, (6*sixth[0], 6*sixth[1])


def comparisons(n, pi, digits):
    """Lower bounds for the Euclidean weight on the unit ball and cross-polytope."""
    # Ball volumes obey V_j = 2*pi*V_(j-2)/j. Use positive lower and upper pi.
    volumes = [(Fraction(1), Fraction(1)), (Fraction(2), Fraction(2))]
    for j in range(2, n+1):
        volumes.append(tuple(2*p*v/j for p, v in zip(pi, volumes[j-2])))
    ball_lower = 2*n*volumes[n-1][0]/volumes[n][1]
    scale = 10 ** (digits+14)
    cross_lower = Fraction(n * root_bounds(n, scale)[0], scale)
    return ball_lower, cross_lower


def decimal(value, digits, upper=False):
    scale = 10**digits
    numerator = value.numerator * scale
    rounded = ceiling(numerator, value.denominator) if upper else numerator // value.denominator
    return f"{rounded//scale}.{rounded%scale:0{digits}d}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dimensions", type=int, nargs="*", default=[2, 3, 4, 6, 8, 10])
    parser.add_argument("--digits", type=int, default=12)
    args = parser.parse_args()
    if min(args.dimensions) < 1 or args.digits < 1:
        parser.error("dimensions and digits must be positive")
    digits = args.digits
    references, pi = reference_values(digits)
    print("n  Euclidean interval  order  l1  linfinity  ball_lower  cross_lower")
    for n in args.dimensions:
        low, high, k = euclidean(n, digits)
        if n in references:
            a, b = references[n]
            if not (low <= b and a <= high):
                raise ArithmeticError(f"closed form does not overlap in dimension {n}")
        ball, cross = comparisons(n, pi, digits)
        if n > 1 and min(ball, cross) <= high:
            raise ArithmeticError(f"comparison not certified in dimension {n}")
        enclosure = f"[{decimal(low, digits)}, {decimal(high, digits, True)}]"
        print(n, enclosure, k, n*(n+1)//2, n, decimal(ball, digits), decimal(cross, digits))

    # Dropping permutation symmetry: w(x,y)=2|x|+|y|, half-side ratio t.
    def rectangle(t):
        return 3 + t + Fraction(1, 2)/t

    short, square = rectangle(Fraction(3, 4)), rectangle(Fraction(1))
    if not short < square:
        raise ArithmeticError("counterexample check failed")
    print(f"Non-permutation-symmetric weight: rectangle {short} < square {square}")


if __name__ == "__main__":
    main()
