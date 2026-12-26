"""Independent checks of the sharp rectangle bound for partial derivatives.

Run: python -B mixed_check.py  (Python 3.11+; standard library only).
Or:  python -B mixed_check.py U V c d  (decimal or rational inputs).

The functions under test are evaluated by their values, not by the analytic
partial derivative formulae.  The finite differences and minimizer search are
numerical diagnostics, not proofs.  The separate rejection test uses only
integers and rational upper sums, hence gives a certified obstruction for
each chosen challenger, without trusting the floating-point minimizer.
"""

import argparse
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
from functools import lru_cache
from math import isqrt


ZERO, ONE, TWO = map(Decimal, ("0", "1", "2"))
STEP = Decimal("1e-70")
TOLERANCE = Decimal("1e-17")


def require(condition, explanation):
    if not condition:
        raise AssertionError(explanation)


@lru_cache(maxsize=4096)
def profile(aspect):
    """H(aspect) and its derivative with respect to log(aspect)."""
    root = (1 + aspect * aspect).sqrt()
    quotient = (root + aspect).ln() / aspect
    return (root + quotient) / 2, (root - quotient) / 2


def optimum(horizontal, vertical):
    def slope(aspect):
        return (horizontal * profile(aspect)[1]
                - vertical * profile(ONE / aspect)[1])

    left, right = ONE, ONE
    while slope(left) > 0:
        left /= 2
    while slope(right) < 0:
        right *= 2
    for _ in range(360):
        if left == right:
            break
        middle = (left + right) / 2
        if slope(middle) < 0:
            left = middle
        else:
            right = middle
    aspect = (left + right) / 2
    sharp = (horizontal * profile(aspect)[0]
             + vertical * profile(ONE / aspect)[0])
    require(abs(slope(aspect)) < Decimal("1e-97") * sharp,
            "poor stationary point")
    require(sharp > horizontal + vertical, "lost strict gap")
    return aspect, sharp


def rational_upper_sum(aspect, steps=4096):
    """H(t) <= right Riemann sum, with every square root rounded up."""
    numerator, denominator = aspect.numerator, aspect.denominator
    base = denominator * steps
    scale = 10**24
    total = sum(isqrt((base**2 + (index*numerator)**2) * scale**2) + 1
                for index in range(1, steps + 1))
    return Fraction(total, scale * base * steps)


def reject(horizontal, vertical, aspect, candidate):
    """A successful return certifies that a specified gap is impossible."""
    horizontal, vertical = Fraction(horizontal), Fraction(vertical)
    aspect, candidate = Fraction(aspect), abs(Fraction(candidate))
    require(min(horizontal, vertical, aspect) > 0, "positive inputs required")
    ceiling = (horizontal * rational_upper_sum(aspect)
               + vertical * rational_upper_sum(1 / aspect))
    require(ceiling < candidate, "this rectangle does not reject the candidate")
    return ceiling


@lru_cache(maxsize=64)
def log_on_unit_interval(argument):
    """Rational bounds for log(argument), 1 <= argument <= 2.

    Expand 2*atanh(z), z=(argument-1)/(argument+1) <= 1/3.
    Round each retained term downward and add a geometric tail bound.
    """
    require(1 <= argument <= 2, "log argument not reduced")
    z = (argument - 1)/(argument + 1)
    numerator, denominator = z.numerator, z.denominator
    scale, count = 10**100, 100
    total = 0
    for index in range(count):
        total += (2 * scale * numerator) // ((2*index + 1) * denominator)
        numerator *= z.numerator**2
        denominator *= z.denominator**2
    first_omitted = 2*count + 1
    remainder = Fraction(18, 8 * first_omitted * 3**first_omitted)
    return Fraction(total, scale), Fraction(total+count, scale) + remainder


def log_bounds(argument):
    require(argument >= 1, "need argument >= 1")
    exponent = argument.numerator.bit_length() - argument.denominator.bit_length()
    if (1 << exponent) > argument:
        exponent -= 1
    reduced = argument / (1 << exponent)
    low, high = log_on_unit_interval(reduced)
    lo_two, hi_two = log_on_unit_interval(Fraction(2))
    return low + exponent * lo_two, high + exponent * hi_two


def rational_profile(aspect):
    """Bounds on H(t) and t H'(t) = sqrt(1+t^2)-H(t), t>0."""
    scale = 10**100
    square = 1 + aspect**2
    floor = isqrt((square.numerator * scale**2) // square.denominator)
    root_low, root_high = Fraction(floor, scale), Fraction(floor+1, scale)
    log_low = log_bounds(aspect+root_low)[0]
    log_high = log_bounds(aspect+root_high)[1]
    low = (root_low + log_low / aspect)/2
    high = (root_high + log_high / aspect)/2
    return low, high, root_low-high, root_high-low


def threshold_bounds(horizontal, vertical):
    """Enclose the infimum without assuming that the proposed t is optimal."""
    require(min(horizontal, vertical) >= 0, "budgets must be nonnegative")
    if not horizontal or not vertical:
        return horizontal + vertical, horizontal + vertical
    # Even a poor trial ratio yields a valid enclosure. Keep the proposal
    # independent of the rational proof; for extreme scales use a rough ratio.
    ratio = vertical/horizontal
    power = ratio.numerator.bit_length() - ratio.denominator.bit_length()
    if abs(power) <= 300:
        with localcontext() as context:
            context.prec = 154
            trial, _ = optimum(Decimal(ratio.denominator), Decimal(ratio.numerator))
            trial = Fraction(format(trial, ".65g"))
    else:
        trial = Fraction(2)**(power//3)
    left = rational_profile(trial)
    right = rational_profile(1/trial)
    low = horizontal*left[0] + vertical*right[0]
    high = horizontal*left[1] + vertical*right[1]
    slope_low = horizontal*left[2] - vertical*right[3]
    slope_high = horizontal*left[3] - vertical*right[2]
    # For s<=t use the convex tangent of F at t, otherwise that of F(1/u)
    # at 1/t. Together these imply F(s)>=F(t)-abs(t*F'(t)).
    lower = max(horizontal+vertical, low-max(abs(slope_low), abs(slope_high)))
    require(lower <= high, "invalid rational enclosure")
    return lower, high


def decide(horizontal, vertical, first, second):
    horizontal, vertical, first, second = map(
        Fraction, (horizontal, vertical, first, second))
    lower, upper = threshold_bounds(horizontal, vertical)
    gap = abs(first-second)
    if not horizontal or not vertical:
        fit = "YES" if gap <= upper else "NO"
        true = "YES" if not gap else "NO"
    else:
        fit = "YES" if gap <= lower else ("NO" if gap > upper else "UNRESOLVED")
        true = ("YES" if gap < lower or gap <= horizontal+vertical
                else "NO" if gap >= upper else "UNRESOLVED")
    return lower, upper, fit, true


def display(value, direction):
    with localcontext() as context:
        context.prec = 32
        context.rounding = direction
        return str(Decimal(value.numerator) / Decimal(value.denominator))


def report(arguments):
    lower, upper, fit, true = decide(*arguments)
    print("threshold:", display(lower, ROUND_FLOOR), "<= C <=",
          display(upper, ROUND_CEILING))
    print("fit coefficients:", fit)
    print("actual mixed partials:", true)
    print("YES means existence only. UNRESOLVED means bounds too close.")


@lru_cache(maxsize=8192)
def primitive(length, height):
    """Integral of sqrt(s*s + height*height) on [0,length], height > 0."""
    radius = (length * length + height * height).sqrt()
    return (length * radius
            + height * height * ((length + radius) / height).ln()) / 2


def build_case(horizontal, vertical, aspect, sharp, fraction):
    """At 1 test the extremizer; below 1 enforce the two true mixed traces."""
    gap = sharp * fraction
    # Include a nonzero common shift; adding the same xy term changes no error.
    second = -gap / 3
    first = second + gap
    base = width = extent = peak = ZERO
    if fraction < 1:
        extent = min(ONE, aspect, ONE/aspect,
                     (1-fraction)*vertical/(4*fraction*horizontal),
                     (1-fraction)*horizontal/(4*fraction*vertical)) / 2
        peak = (1-fraction)/(1+fraction)
        width = extent / (1+peak)
        base = peak * width

    def bump(argument):
        if argument >= extent:
            return ZERO
        if argument <= base:
            return argument - argument * argument / (2 * base)
        if argument <= base + width/2:
            return base/2 - peak * (argument-base)**2 / width
        return peak * (extent-argument)**2 / width

    def value(x, y):
        if not x or not y:
            return ZERO
        u, v = abs(x), abs(y)
        if u <= aspect * v:
            result = first*u*v - fraction*horizontal*primitive(u, v)
            result += fraction*horizontal*v*v*bump(u/v)
        else:
            result = second*u*v + fraction*vertical*primitive(v, u)
            result -= fraction*vertical*u*u*bump(v/u)
        return result if (x > 0) == (y > 0) else -result

    ratios = {ONE, aspect, ONE/10, TWO, Decimal("1e-16"), Decimal("1e16")}
    for factor in ("0.5", "0.99999999", "1.00000001", "2"):
        ratios.add(aspect * Decimal(factor))
    if fraction < 1:
        for z in (base/2, base, base+width/4, base+width/2,
                  base+3*width/4, extent, 2*extent):
            ratios.update((z, ONE/z))
    return first, second, value, ratios


def check_case(horizontal, vertical, aspect, sharp, fraction):
    first, second, value, ratios = build_case(
        horizontal, vertical, aspect, sharp, fraction)
    max_horizontal = max_vertical = ZERO
    count = 0
    points = {(ONE, ZERO), (ZERO, ONE)}
    points.update((min(ONE, t), min(ONE, ONE/t)) for t in ratios)
    for u, v in points:
        for x, y in {(u,v), (-u,v), (u,-v), (-u,-v)}:
            radius = (x*x+y*y).sqrt()
            dx = (value(x+STEP, y) - value(x-STEP, y)) / (2*STEP)
            dy = (value(x, y+STEP) - value(x, y-STEP)) / (2*STEP)
            # f(x,0)=f(0,y)=0, hence f_x(x,0)=f_y(0,y)=0.
            error_x = abs(dx-first*y)/(horizontal*radius)
            error_y = abs(dy-second*x)/(vertical*radius)
            max_horizontal = max(max_horizontal, error_x)
            max_vertical = max(max_vertical, error_y)
            if not x:
                wanted = first if fraction < 1 else first-horizontal
                require(abs(dx/y-wanted) < TOLERANCE*horizontal,
                        "incorrect trace at x=0")
            if not y:
                wanted = second if fraction < 1 else second+vertical
                require(abs(dy/x-wanted) < TOLERANCE*vertical,
                        "incorrect trace at y=0")
            count += 1
    require(max(max_horizontal, max_vertical) <= 1+TOLERANCE,
            f"model violation: {max_horizontal}, {max_vertical}")
    if fraction == 1:
        require(min(max_horizontal, max_vertical) >= 1-TOLERANCE,
                "sharp example did not saturate both inequalities")
    else:
        require(max(max_horizontal, max_vertical) < 1,
                "interior example did not stay strictly inside")
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("values", nargs="*", help="U V c d; omit to run all checks")
    arguments = parser.parse_args().values
    if arguments:
        if len(arguments) != 4:
            parser.error("expected U V c d")
        try:
            report(arguments)
        except (AssertionError, ValueError, ArithmeticError) as error:
            parser.error(str(error))
        return
    for arguments, expected in [
            (("1", "1", "2.29", "0"), ("YES", "YES")),
            (("1", "1", "2.30", "0"), ("NO", "NO")),
            (("0", "1", "1", "0"), ("YES", "NO")),
            (("1", "0", "0", "1/2"), ("YES", "NO")),
            (("0", "0", "-1", "-1"), ("YES", "YES")),
            (("1", "1", "0", "2.30"), ("NO", "NO"))]:
        require(decide(*arguments)[2:] == expected, "classification error")
    with localcontext() as context:
        context.prec = 154
        pairs = [("1","1"), ("1","3"), ("3","1"), ("0.03","7"),
                 ("7","0.03"), ("1","1e-12"), ("1e-12","1"),
                 ("1e24","1"), ("1","1e24")]
        fractions = [ONE, Decimal("0.01"), Decimal("0.73"),
                     Decimal("0.99999999")]
        total = 0
        print("U  V  optimal x/y  sharp gap  sample count  reject 1.001*C")
        for left, right in pairs:
            horizontal, vertical = Decimal(left), Decimal(right)
            aspect, sharp = optimum(horizontal, vertical)
            if horizontal == vertical:
                reference = TWO.sqrt() + (1+TWO.sqrt()).ln()
                require(abs(sharp-reference) < Decimal("1e-120"),
                        "isotropic benchmark failed")
            count = sum(check_case(horizontal, vertical, aspect, sharp, scale)
                        for scale in fractions)
            total += count
            # Once rounded, these inputs are treated as exact rationals.
            witness = Fraction(format(aspect, ".17g"))
            challenger = Fraction(format(sharp*Decimal("1.001"), ".25g"))
            reject(left, right, witness, challenger)
            low, high, fit, actual = decide(left, right, challenger, 0)
            require(low <= Fraction(sharp) <= high, "independent bound mismatch")
            require(fit == actual == "NO", "failed to detect rejection")
            print(left, right, format(aspect, ".12g"), format(sharp, ".15g"),
                  count, "YES")
        print(f"PASS: {len(pairs)*len(fractions)} constructions, {total} points,"
              f" {len(pairs)} rational rejections.")
        print("Finite differences are diagnostics, not proof of sharpness.")


if __name__ == "__main__":
    main()
