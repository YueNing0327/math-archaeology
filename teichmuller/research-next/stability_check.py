"""Exact rational stress test for cube-stability.md, Python 3.10+.

For integer boxes, integrate the k largest absolute coordinates on each
face without quadrature. Test the deficit transfer and the sharper stability
bound for the maximum norm. The finite checks do not prove either theorem.
"""

from fractions import Fraction
from math import prod
from random import Random


def exterior_count_polynomials(free_intervals, left, right):
    """Return polynomials by number of free coordinates with |x_i|>t.

    No interval endpoint has absolute value strictly between left and right.
    Each intersection length with [-t,t] is therefore affine on this cell.
    Convolving 'inside + outside * z' over all coordinates gives polynomials
    in t indexed by the power of z. Coefficients are in ascending order.
    """
    volumes = [[1]]
    for low, high in free_intervals:
        length_left = max(0, min(high, left) - max(low, -left))
        length_right = max(0, min(high, right) - max(low, -right))
        slope, remainder = divmod(length_right - length_left, right - left)
        if remainder:
            raise ArithmeticError("Missing absolute-coordinate breakpoint")
        intercept = length_left - slope * left
        size = len(volumes) + 1
        next_volumes = [[0] * size for _ in range(size)]
        for count, polynomial in enumerate(volumes):
            for degree, value in enumerate(polynomial):
                next_volumes[count][degree] += intercept * value
                next_volumes[count][degree + 1] += slope * value
                next_volumes[count + 1][degree] += (high - low - intercept) * value
                next_volumes[count + 1][degree + 1] -= slope * value
        volumes = next_volumes
    return volumes


def weighted_perimeters(box):
    """Integrate sum of k largest absolute coordinates for 1<=k<=n.

    Layer cake: the integrand is the t-integral of min(k,N(t)), where N
    counts all |x_i|>t, including the fixed coordinate on each of two faces.
    On an axis-parallel face the one-norm of the unit normal is 1.
    """
    dimension = len(box)
    cuts = sorted({0} | {abs(x) for pair in box for x in pair})
    values = [Fraction(0)] * dimension
    for index, (lower, upper) in enumerate(box):
        free = box[:index] + box[index + 1:]
        for left, right in zip(cuts, cuts[1:]):
            volumes = exterior_count_polynomials(free, left, right)
            for count, polynomial in enumerate(volumes):
                integral = sum(
                    Fraction(coefficient * (right**power - left**power), power)
                    for power, coefficient in enumerate(polynomial, 1)
                    if coefficient
                )
                if integral < 0:
                    raise ArithmeticError("Negative volume integral")
                if not integral:
                    continue
                lower_count = count + (abs(lower) > left)
                upper_count = count + (abs(upper) > left)
                for k in range(1, dimension + 1):
                    values[k - 1] += integral * (min(k, lower_count) + min(k, upper_count))
    return values


def box_samples():
    """Random but reproducible integer boxes, each of volume 32**n."""
    random = Random(1729)
    for dimension in range(2, 7):
        for trial in range(50):
            exponents = [random.randint(2, 6) for _ in range(dimension)]
            exponents[-1] = 4 * dimension - sum(exponents[:-1])
            if min(exponents) < 0:
                continue  # Only integer half-lengths are part of this test.
            if trial == 0:
                exponents = [4] * dimension
            centers = [random.randrange(-16, 17) if trial else 0 for _ in range(dimension)]
            yield [(x - 2**j, x + 2**j) for x, j in zip(centers, exponents)]


def check_box(box):
    dimension = len(box)
    volume = prod(b - a for a, b in box)
    if volume != 32**dimension:
        raise ArithmeticError(f"Volume mismatch: {box}")
    overlap = prod(max(0, min(16, b) - max(-16, a)) for a, b in box)
    alpha = 2 * (1 - Fraction(overlap, volume))
    perimeters = weighted_perimeters(box)
    # For the sum of top k absolute coordinates, the cube constant is
    # n times the expected sum of the k largest of (1,U_2,...,U_n).
    gaps = [
        value / volume - Fraction(k * (2 * dimension - k + 1), 2)
        for k, value in enumerate(perimeters, 1)
    ]
    maximum_gap = gaps[0]  # The weight w(x)=max_i |x_i|, not max(gaps).
    for k, gap in enumerate(gaps, 1):
        if gap < Fraction(k, dimension) * maximum_gap:
            raise AssertionError(f"Deficit transfer failed: {box}, k={k}")
    p = Fraction(dimension - 1, dimension)
    # Check sign before raising to the n-th power; no irrational roots.
    if maximum_gap < 0 or (4 * maximum_gap / p)**dimension * (1 + alpha/2) < alpha**(2 * dimension):
        raise AssertionError(f"Stability failed: {box}")
    if alpha == 0 and any(gaps):
        raise AssertionError(f"Centered cube did not attain equality: {box}")


def main():
    count = combinations = 0
    for box in box_samples():
        check_box(box)
        count += 1
        combinations += len(box)
    print(f"PASS: {count} boxes; {combinations} box/norm pairs; exact rational arithmetic.")


if __name__ == "__main__":
    main()
