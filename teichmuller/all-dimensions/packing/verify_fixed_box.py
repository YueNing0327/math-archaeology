"""Finite slice checks in binary64; the separate deduction uses Decimal."""

from collections import Counter
from decimal import Decimal, localcontext
from itertools import groupby, product


TOLERANCE = 1e-12


def measure(rows, p, x):
    """Rows give (z width, sorted maximal occupied y intervals), bottom first."""
    area = demand = bad_above = 0.0
    top = 1.0
    for width, intervals in reversed(rows):
        area += width * sum(right - left for left, right in intervals)
        bad = bool(intervals) and not (len(intervals) == 1 and intervals[0][0] == 0)
        # On a bad row z + |E above z| is constant all the way to its top.
        wall = top + bad_above if bad else 0.0
        if bad:
            bad_above += width
        top -= width

        # Integrate K directly over each gap, clipping at x only here, not in E.
        cost = occupied_right = 0.0
        cursor = x
        for left, right in reversed(((0.0, 0.0),) + intervals):
            if left >= x:
                continue
            right = min(right, x)
            omega = (1 - 1 / p) * (1 - (1 - occupied_right / x) ** p)
            cost += (cursor - right) * omega
            occupied_right += right - left
            cursor = left
        demand += width * max(0.0, cost - wall)
    return area, demand


def kernel(p, s):
    return (1 - 1 / p) * ((1 - s) - (1 - s) ** (p + 1))


def plateau(p, x):
    s = 1 - (p + 1) ** (-1 / p)
    width = x * kernel(p, s) / 2
    return s, width, width * x * s, 1 - width * x * (1 - s)


def optimum(p, x, area):
    s, width, lower, upper = plateau(p, x)
    if area == 0 or area == 1:
        return "edge", 0.0, 0.0, 0.0
    if area < lower:
        regime = "small"
        left, right = 0.0, s
        for _ in range(60):
            s = (left + right) / 2
            # s(f - s f') = 2 A / x^2.
            value = s * (1 - 1 / p) * (1 - (1 + p * s) * (1 - s) ** p)
            if value < 2 * area / x**2:
                left = s
            else:
                right = s
        width = area / (x * s)
    elif area > upper:
        regime = "large"
        gap = (2 * (1 - area) / ((p - 1) * x**2)) ** (1 / (p + 2))
        s = 1 - gap
        width = (1 - area) / (x * gap)
    else:
        regime = "middle"
    return regime, width * (x * kernel(p, s) - width), s, width


def grid_rows(mask, y_edges, z_edges):
    rows = []
    for index, (bottom, top) in enumerate(zip(z_edges, z_edges[1:])):
        intervals = []
        for occupied, cells in groupby(range(3), lambda cell: (mask >> (3 * index + cell)) & 1):
            if occupied:
                run = list(cells)
                intervals.append((y_edges[run[0]], y_edges[run[-1] + 1]))
        rows.append((top - bottom, tuple(intervals)))
    return rows


def integral_min(a, b):
    """Integral of min(r,t) over [0,a] x [0,b]."""
    short, long = sorted((a, b))
    return short**2 * (3 * long - short) / 6


def weighted_error(rows, x, alpha, c, beta):
    error = bottom = 0.0
    for width, intervals in rows:
        if bottom >= beta * x:
            break
        high = beta - bottom / x
        bottom += width
        low = max(0.0, beta - bottom / x)
        cuts = {0.0, alpha * x, x}
        cuts.update(y for interval in intervals for y in interval if 0 < y < x)
        cuts = sorted(cuts)
        for left, right in zip(cuts, cuts[1:]):
            midpoint = (left + right) / 2
            occupied = any(start < midpoint < end for start, end in intervals)
            if occupied == (midpoint > alpha * x):
                continue
            # Change variables to beta-z/x and c |y/x-alpha| on one side of alpha*x.
            near, far = sorted(c * abs(y / x - alpha) for y in (left, right))
            error += (integral_min(high, far) - integral_min(high, near)
                      - integral_min(low, far) + integral_min(low, near))
    return error * x**2 / c


def check_support(rows, p, x, s, area, demand):
    alpha = 1 - s
    c = (p - 1) * alpha ** (p - 1)
    slope = alpha * c - (1 - 1 / p) * (1 - alpha**p)
    u, v = max(slope, 0.0), max(-slope, 0.0)
    beta = (kernel(p, s) - u * s - v * alpha) / 2
    error = weighted_error(rows, x, alpha, c, beta)
    bound = u * area + v * (1 - area) + (beta * x) ** 2
    if not (error >= -TOLERANCE and demand + error <= bound + TOLERANCE):
        raise ArithmeticError((p, x, s, rows, area, demand, error, bound))
    return error, demand + error - bound


def check_masks(parameters):
    grids = [
        ((0, 1 / 3, 2 / 3, 1), (0, 1 / 3, 2 / 3, 1)),
        ((0, 1 / 4, 5 / 8, 1), (0, 1 / 128, 1 / 16, 1)),
    ]
    counts, positive = Counter(), Counter()
    worst_excess = 0.0
    support_tests = both_positive = 0
    worst_support_excess = 0.0
    for (p, x), grid, mask in product(parameters, grids, range(512)):
        rows = grid_rows(mask, *grid)
        area, demand = measure(rows, p, x)
        regime, bound, _, _ = optimum(p, x, area)
        counts[regime] += 1
        if demand > TOLERANCE:
            positive[regime] += 1
        if not demand <= bound + TOLERANCE:
            raise ArithmeticError((p, x, grid, mask, area, demand, bound))
        worst_excess = max(worst_excess, demand - bound)
        peak = 1 - (p + 1) ** (-1 / p)
        for s in (peak / 2, peak, (1 + peak) / 2):
            error, excess = check_support(rows, p, x, s, area, demand)
            support_tests += 1
            both_positive += min(error, demand) > TOLERANCE
            worst_support_excess = max(worst_support_excess, excess)
    if set(positive) != {"small", "middle", "large"}:
        raise ArithmeticError(("missing nontrivial cases", positive))
    print(f"{sum(counts.values())} grid tests: {dict(counts)}; positive: {dict(positive)}")
    print(f"Maximum positive excess: {worst_excess:.3g}")
    print(f"{support_tests} weighted support tests: {both_positive} with both terms positive; "
          f"maximum positive excess {worst_support_excess:.3g}")


def check_equality(parameters):
    area_error = demand_error = 0.0
    for p, x in parameters:
        _, _, lower, upper = plateau(p, x)
        for area in (lower / 2, lower, (lower + upper) / 2, upper, (1 + upper) / 2):
            _, bound, s, width = optimum(p, x, area)
            # Fill the two unused regions in the same proportion.
            fill = min(1.0, max(0.0, (area - width * x * s) / (1 - width * x)))
            rows = [(width, ((x * (1 - s), x + fill * (1 - x)),)),
                    (1 - width, ((0, fill),) if fill else ())]
            measured, demand = measure(rows, p, x)
            if not (abs(measured - area) <= TOLERANCE and abs(demand - bound) <= TOLERANCE):
                raise ArithmeticError((p, x, area, measured, demand, bound))
            area_error = max(area_error, abs(measured - area))
            demand_error = max(demand_error, abs(demand - bound))
    print(f"{5 * len(parameters)} equality tests including both transitions: "
          f"maximum area error {area_error:.3g}, demand error {demand_error:.3g}")


def peak_deduction():
    # Three-point Gauss-Legendre quadrature is exact on this quartic before rounding.
    with localcontext() as context:
        context.prec = 50
        p = Decimal("9.4108912795")
        alpha = (p + 1) ** (-1 / p)
        c = (p - 1) * alpha ** (p - 1)
        beta = alpha * (1 - 1 / p) * (1 - alpha**p) / 2
        midpoint = min(beta, c * (1 - alpha)) / 2
        offset = midpoint * (Decimal(3) / 5).sqrt()

        def integrand(t):
            return (beta - t) ** 2 * (1 - (alpha + t / c) ** 2) / 8

        deduction = midpoint * (5 * integrand(midpoint - offset) + 8 * integrand(midpoint)
                                + 5 * integrand(midpoint + offset)) / 9
        print(f"p={p}, s={1-alpha:.24f}, beta={beta:.24f}, upper={2*midpoint:.24f}, "
              f"J={deduction:.32g}")


if __name__ == "__main__":
    parameters = list(product((1.5, 2, 5, 9), (1 / 2, 13 / 16, 1)))
    check_masks(parameters)
    check_equality(parameters)
    peak_deduction()
