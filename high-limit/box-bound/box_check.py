"""Small exact audits of projection, median scale and the full perimeter bound.

Uses only rational arithmetic for p=infinity; it is an endpoint check, not a
proof for arbitrary grids or finite exponents. Run: python -B box_check.py
"""

from fractions import Fraction as Q
from itertools import pairwise, product
from math import lcm


def mean_max(floor, intervals):
    """Mean max of floor and independent uniforms using the piecewise CDF."""
    cuts = sorted({floor} | {x for pair in intervals for x in pair if x > floor})
    integral = Q(0)
    for left, right in pairwise(cuts):
        polynomial = [Q(1)]
        for lo, hi in intervals:
            if left >= hi:
                continue
            if right <= lo:
                polynomial = []
                break
            prev = polynomial
            polynomial = [Q(0)] * (len(prev) + 1)
            for i, c in enumerate(prev):
                polynomial[i] -= lo * c / (hi - lo)
                polynomial[i + 1] += c / (hi - lo)
        integral += sum(
            c * (right**i - left**i) / i for i, c in enumerate(polynomial, 1)
        )
    return cuts[-1] - integral


def cell_mean(floor, coeff, cell, k):
    return mean_max(floor, [(c * j / k, c * (j + 1) / k) for c, j in zip(coeff, cell)])


def unit_case(coeff):
    intervals = [(Q(0), v) for v in coeff]
    mu = mean_max(Q(0), intervals)
    marginals = [
        mean_max(v, intervals[:j] + intervals[j + 1 :]) - mu
        for j, v in enumerate(coeff)
    ]
    if sum(marginals) != mu:
        raise AssertionError("Euler check")
    ratio = mean_max(mu, intervals) / mu
    if not (1 <= ratio <= Q(5, 4)):
        raise AssertionError(("uniform ratio", coeff, ratio))
    return mu, marginals, ratio


def project(coeff, k):
    _, marginals, _ = unit_case(coeff)
    cells = list(product(range(k), repeat=len(coeff)))
    values = [cell_mean(Q(0), coeff, c, k) for c in cells]
    weights = [r / k for r in marginals]
    scale = lcm(*(z.denominator for z in values + weights))
    values = [int(z * scale) for z in values]
    weights = [int(z * scale) for z in weights]
    line_masks = [
        [
            sum(
                1 << r
                for r, d in enumerate(cells)
                if c[:j] + c[j + 1 :] == d[:j] + d[j + 1 :]
            )
            for j in range(len(coeff))
        ]
        for c in cells
    ]
    gaps = [0] * (1 << len(cells))
    for mask in range(1, len(gaps)):
        bit = mask & -mask
        h = bit.bit_length() - 1
        small = mask ^ bit
        # Adding a cell to a line with l cells increases its squared count by 2*l+1.
        penalty = sum(
            w * (2 * (m & small).bit_count() + 1)
            for w, m in zip(weights, line_masks[h])
        )
        gaps[mask] = gaps[small] + values[h] - penalty
        if gaps[mask] < 0:
            raise AssertionError(("projection", coeff, k, mask))
    if gaps[-1] != 0:
        raise AssertionError("whole cube should saturate")
    print("projection:", coeff, "k", k, "sets", len(gaps) - 1)


def full():
    # In four positive coordinates take cyclic rows max(a*x_i,x_(i+1),2*x_(i+2),3*x_(i+3)).
    # Symmetry and convexity in log half-sides minimize both box objectives at equal sides.
    coeff = (Q(1), Q(2), Q(3))
    mu, _, ratio = unit_case(coeff)
    a = mu
    k = 2
    cells = list(product(range(k), repeat=4))
    indices = {cell: j for j, cell in enumerate(cells)}
    entries = []
    for cell in cells:
        faces = []
        for i in range(4):
            others = tuple(cell[(i + j) % 4] for j in range(1, 4))
            for step in (-1, 1):
                level = cell[i] + (1 if step == 1 else 0)
                if not level:
                    continue  # reflected across zero
                other = cell[:i] + (cell[i] + step,) + cell[i + 1 :]
                bit = 1 << indices[other] if other in indices else 0
                faces.append((bit, k * cell_mean(a * level / k, coeff, others, k)))
        entries.append(faces)
    scale = lcm(mu.denominator, *(z.denominator for row in entries for _, z in row))
    entries = [[(bit, int(z * scale)) for bit, z in row] for row in entries]
    best = None
    for mask in range(1, 1 << len(cells)):
        total = sum(
            cost
            for i, row in enumerate(entries)
            if (mask >> i) & 1
            for neighbor, cost in row
            if not mask & neighbor
        )
        cost = Q(total, mask.bit_count() * scale)
        if cost < 4 * mu:
            raise AssertionError(("4D lower bound", mask, cost, 4 * mu))
        best = cost if best is None else min(cost, best)
    if cost != 4 * mu * ratio:
        raise AssertionError("full cube perimeter")
    print(
        "4D nonempty masks",
        mask,
        "lower",
        4 * mu,
        "best grid",
        best,
        "unit cube",
        cost,
        "unit cube/lower",
        ratio,
        float(ratio),
    )


if __name__ == "__main__":
    if unit_case([Q(1)])[2] != Q(5, 4):
        raise AssertionError("1D auxiliary bound should be tight")
    count = 0
    for m in range(1, 6):
        for coeff in product((Q(1, 5), Q(1), Q(3)), repeat=m):
            unit_case(list(coeff))
            count += 1
    print("exact marginal and ratio cases", count)
    project((Q(1), Q(3)), 4)
    project((Q(1), Q(2), Q(3)), 2)
    full()
    print("PASS: rational endpoint tests only")
