"""Check the two-mode certificate in small.md. Python 3, standard library only."""

from decimal import Decimal, localcontext
from fractions import Fraction
from math import isqrt


def quartic(t):
    return 10 * t**4 - 8 * t**3 + 33 * t**2 - 42 * t + 12


def sqrt_bounds(value):
    scale = 2**140
    integer = isqrt(value.numerator * scale**2 // value.denominator)
    return Fraction(integer, scale), Fraction(integer + 1, scale)


def enclose_unit_case():
    """Rational bounds; no floating point or approximate root finder."""
    left, right = Fraction(4, 5), Fraction(5, 6)
    assert quartic(left) == Fraction(-12, 25)
    assert quartic(right) == Fraction(71, 648)
    # Both sides before squaring are positive here. Five checks give
    # the polynomial identity since the difference has degree at most four.
    for t in range(5):
        difference = (4 - t)**2 * (4 - 8*t + 9*t*t) - (13*t - 8)**2 * (4 + t*t)
        assert difference == -16 * quartic(t)
    for _ in range(120):
        middle = (left + right) / 2
        if quartic(middle) > 0:
            right = middle
        else:
            left = middle
    assert quartic(left) <= 0 < quartic(right)
    # Both radicands are increasing on [4/5, 5/6].
    a_lo, _ = sqrt_bounds(4 + left**2)
    _, a_hi = sqrt_bounds(4 + right**2)
    b_lo, _ = sqrt_bounds(4 - 8*left + 9*left**2)
    _, b_hi = sqrt_bounds(4 - 8*right + 9*right**2)
    low = 4 * (1 + left)
    high = 4 * (1 + right)
    assert low > a_hi + b_hi
    lower = low / (high - a_lo - b_lo)
    upper = high / (low - a_hi - b_hi)
    assert Fraction("2.2400391156157644") < lower < upper < Fraction("2.2400391156157645")
    print("Certified: 2.2400391156157644 < P_5 < 2.2400391156157645")
    midpoint = (left + right) / 2
    return Decimal(midpoint.numerator) / Decimal(midpoint.denominator)


def spectrum(t):
    """Return the lowest modes, S' and S - t*S', all rationalized."""
    t = Decimal(t)
    odd = (4 + t*t).sqrt()
    even = (4 - 8*t + 9*t*t).sqrt()
    alpha = 2*t / (2 + t + odd)
    beta = 10*t / (2 + 3*t + even)
    third = min(2 + t - alpha, 2 + 3*t - beta)
    inner = 2 / (odd * (odd + t)) + 10 / (even * (3*even + 9*t - 4))
    outer = t*t / (odd * (odd + 2)) + 5*t*t / (even * (even + 2 - 2*t))
    return alpha, beta, third, inner, outer


def weight_for(a, b, precision):
    def excess(t):
        _, _, _, inner, outer = spectrum(t)
        return a*a * inner - b*b * outer

    left, right = Decimal(0), a / b
    while excess(right) > 0:
        right *= 2
    for _ in range(4 * precision):
        mid = (left + right) / 2
        if mid == left or mid == right:
            break
        if excess(mid) > 0:
            left = mid
        else:
            right = mid
    return (left + right) / 2


def close(actual, expected):
    assert abs(actual - expected) <= Decimal("1e-24") * max(1, abs(expected)), (actual, expected)


def check_case(a, b):
    """Numerical cross-check for positive lengths, not an interval proof."""
    a, b = Decimal(str(a)), Decimal(str(b))
    if not (a.is_finite() and b.is_finite() and min(a, b) > 0):
        raise ValueError("Expected two positive finite lengths")
    with localcontext() as context:
        # Leave guard digits for edge differences and weighted fluxes.
        context.prec = 48 + abs(a.adjusted() - b.adjusted())
        scale = max(a, b)
        t, residual, gap, points = check_normalized(a / scale, b / scale, context.prec)
        residual *= scale**2
        print(f"a={a:g} b={b:g} t={t:.12g} P={residual:.12g} gap={gap:.8g}")
        if a == b == 1:
            print([(round(float(x), 6), round(float(y), 6)) for x, y in points])
        return t


def check_normalized(a, b, precision):
    t = weight_for(a, b, precision)
    alpha, beta, third, inner, outer = spectrum(t)
    assert 0 < alpha < beta and alpha + beta < third
    close(outer + t*inner, alpha + beta)
    close(a*a * inner / (b*b * outer), 1)
    bound = 2 * (a*a + t*b*b) / (alpha + beta)
    weights = [1, t, t, 1]

    def coordinate(z, eigenvalue):
        norm = sum(x*x for x in z).sqrt()
        values = [bound.sqrt() * x / norm for x in z]
        close(sum(values), 0)
        applied = [Decimal(0)] * 5
        for i, w in enumerate(weights):
            flux = w * (values[i] - values[i+1])
            applied[i] += flux
            applied[i+1] -= flux
        for x, y in zip(values, applied):
            close(x * eigenvalue, y)
        return values

    xs = coordinate([1, 1-alpha, 0, alpha-1, -1], alpha)
    ys = coordinate([1, 1-beta, 2*beta-4, 1-beta, 1], beta)
    points = list(zip(xs, ys))
    for i, limit in enumerate([a, b, b, a]):
        distance = ((xs[i+1]-xs[i])**2 + (ys[i+1]-ys[i])**2).sqrt()
        close(distance / limit, 1)  # Relative even for a very short edge.
    xx = sum(x*x for x in xs)
    yy = sum(y*y for y in ys)
    xy = sum(x*y for x, y in points)
    residual = (xx + yy - ((xx - yy)**2 + 4*xy**2).sqrt()) / 2
    close(residual, bound)
    return t, residual, third - alpha - beta, points


if __name__ == "__main__":
    close(enclose_unit_case(), check_case(1, 1))
    for lengths in [(1, 2), (2, 1), (1, 5), (5, 1), (3, 3), (1000, 1), (1, 10000)]:
        check_case(*lengths)
