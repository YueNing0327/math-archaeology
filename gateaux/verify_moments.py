"""Independent rational checks for the dilation examples; standard Python 3."""
from fractions import Fraction
from math import comb, factorial, prod


def factorial_moment_bounds(order, last=120):
    """Bound sum n**order/n! by a partial sum and a geometric tail."""
    partial = sum(Fraction(n**order, factorial(n)) for n in range(1, last + 1))
    ratio = Fraction((last + 1)**order, (last + 1) * last**order)
    assert ratio < 1
    return partial, partial + Fraction(last**order, factorial(last)) * ratio / (1 - ratio)


def check_moments():
    # M_r = e B_r for r >= 1; the n=0 term changes M_0 only.
    bell = [1]
    exp_lower, exp_upper = (1 + x for x in factorial_moment_bounds(0))
    for r in range(1, 65):
        bell.append(sum(comb(r - 1, i) * bell[i] for i in range(r)))
        lower, upper = factorial_moment_bounds(r)
        assert lower <= exp_upper * bell[r] and upper >= exp_lower * bell[r]
        assert upper - lower < lower * Fraction(1, 10**100)
    print("Moment intervals match e*Bell(r) for r=1..64 (relative width < 1e-100).")
    print("Bell(2), Bell(4), Bell(6), Bell(8):", *bell[2:9:2])
    # The adjacent-term ratio decreases with n. Check both sides of each peak.
    for order, n in [(0, 1), (2, 2), (10, 6), (24, 10), (50, 17)]:
        assert n == 1 or n**order > n * (n - 1)**order
        assert (n + 1)**order < (n + 1) * n**order
    for order, digits, expected in [(0, 6, 16), (24, 2, 2273)]:
        bounds = factorial_moment_bounds(order)
        scaled = Fraction(100 * 10**(order + digits), factorial(10))
        assert all(round(scaled / moment) == expected for moment in bounds)
    print("Peak indices: 1, 2, 6, 10, 17. Tenth share: 0.000016% vs 22.73%.")


def integral_bounds():
    """At x=1/10 enclose integral_0^infty exp(-s)/(1+(s/10)^2) ds."""
    # Composite trapezoid on [0,24]. Partial fractions give |f''|<=1+.2+.02<2.
    scale, steps, stop = 10**32, 4096, 24
    count = stop * steps
    # Alternating bounds on exp(-1/steps), converted to outward fixed point.
    series = sum(Fraction((-1)**i, factorial(i) * steps**i) for i in range(10))
    low_ratio = int(scale * series)
    high_ratio = int(scale * (series + Fraction(1, factorial(10) * steps**10))) + 1
    low_exp = high_exp = scale
    lower = upper = 0
    numerator = (10 * steps)**2
    for i in range(count + 1):
        denominator = numerator + i * i
        weight = 1 if i == 0 or i == count else 2
        lower += weight * (low_exp * numerator // denominator)
        upper += weight * (high_exp * numerator // denominator + 1)
        if i != count:
            low_exp = low_exp * low_ratio // scale
            high_exp = high_exp * high_ratio // scale + 1
    error = Fraction(stop * 2, 12 * steps**2)
    tail = Fraction(high_exp, scale)
    return (Fraction(lower, 2 * steps * scale) - error,
            Fraction(upper, 2 * steps * scale) + error + tail)


def check_integral():
    polynomial = sum(Fraction((-1)**k * factorial(2*k), 10**(2*k)) for k in range(5))
    first = Fraction(factorial(10), 10**10)
    predicted = (polynomial - first, polynomial - first / (1 + Fraction(132, 100)))
    lower, upper = integral_bounds()
    assert predicted[0] < lower <= upper < predicted[1]
    for label, (left, right) in (("remainder", predicted), ("trapezoid", (lower, upper))):
        print(f"Integral ({label}): [{int(left*10**9)}, {int(right*10**9)+1}] / 1e9")


def check_interpolation():
    for a in range(1, 9):
        for length in (2*a, 3*a):
            for n in range(length+1, length+5):
                for sign in (-1, 1):
                    direct = prod(Fraction(sign*n-h, a-h)
                                  for h in range(-length, length+1) if h != a)
                    closed = Fraction(factorial(n+length), factorial(n-length-1)
                                      * (n-sign*a) * factorial(length+a) * factorial(length-a))
                    assert abs(direct) == closed
    print("128 signed interpolation products match the tail formula exactly.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    check_moments()
    check_integral()
    check_interpolation()
