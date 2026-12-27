"""Verified Riemann bounds for all 2x2x2x2 masks on one cyclic price table.

Positive orthant, reflected on coordinate planes. Each row puts 7/4 on
itself and 1, 2, 3 on the next coordinates (outside the p-th powers).
Integer p=6,13,33. Uses no floating point for any assertion.
"""

from fractions import Fraction as Q
from itertools import product
from math import prod

SCALE = 10**6


def root(x, p):
    lo = 0
    hi = 1 << ((x.bit_length() + p - 1) // p)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**p <= x:
            lo = mid
        else:
            hi = mid
    return lo


def verify(p, k=6):
    # Each grid cell has side 1/2. Subdivide it k times in each direction.
    # All geometry uses denominator 4*k, costs have another SCALE factor.
    side = 4 * k
    bases = [(t * SCALE) ** p for t in range(3 * side + 1)]

    def norm(own, x, y, z):
        return root(bases[own] + bases[x] + bases[2 * y] + bases[3 * z], p)

    grid = list(product(range(2 * k + 1), repeat=3))
    brackets = []
    for own in (0, 7 * k):
        # Multilinear interpolation is an upper bound by separate convexity.
        upper = sum(
            (1 + norm(own, 2 * x, 2 * y, 2 * z))
            * prod(1 if v in (0, 2 * k) else 2 for v in (x, y, z))
            for x, y, z in grid
        )
        lower = (
            sum(
                norm(own, 2 * x + 1, 2 * y + 1, 2 * z + 1)
                for x, y, z in product(range(2 * k), repeat=3)
            )
            * 8
        )
        brackets.append((lower, upper))
    factor = (4 * k) ** 3
    (mu_lo, mu_hi), (cost_lo, cost_hi) = brackets
    # Enclose the reduced cost for one row at the unit cube (its minimum
    # by cyclic symmetry and convexity in logarithmic side-lengths).
    a = 7 * k * SCALE * factor
    D_lo = root(a**p + mu_lo**p, p)
    D_hi = root(a**p + mu_hi**p, p) + 1
    if not (
        mu_lo <= mu_hi
        and cost_lo <= cost_hi
        and cost_hi * 4 * (p + 1) <= (5 * p + 3) * D_lo
    ):
        raise AssertionError(("coefficient bound", p))
    faces = {}
    for c in product(range(2), repeat=3):
        for height in (1, 2):
            own = 7 * k * height // 2
            faces[height, c] = sum(
                norm(own, *(2 * (k * j + r) + 1 for j, r in zip(c, indices)))
                for indices in product(range(k), repeat=3)
            )
    cells = list(product(range(2), repeat=4))
    lookup = {c: 1 << i for i, c in enumerate(cells)}
    entries = []
    for c in cells:
        row = []
        for i in range(4):
            face = tuple(c[(i + j) % 4] for j in range(1, 4))
            for step in (-1, 1):
                h = c[i] + int(step == 1)
                if h:
                    neighbor = c[:i] + (c[i] + step,) + c[i + 1 :]
                    row.append((lookup.get(neighbor, 0), faces[h, face]))
        entries.append(row)
    smallest = None
    for mask in range(1, 1 << 16):
        total = sum(
            fee
            for i, row in enumerate(entries)
            if mask >> i & 1
            for neighbor, fee in row
            if not (neighbor & mask)
        )
        # 2 for cell surface / volume; 4 rows in D.
        relative = Q(2 * total * factor, mask.bit_count() * k**3 * 4 * D_hi)
        if relative < 1:
            raise AssertionError(("grid lower bound", p, mask, relative))
        if smallest is None or relative < smallest:
            smallest = relative
    print(
        "p",
        p,
        "masks",
        mask,
        "min certified cost / upper D",
        round(float(smallest), 7),
        "unit cube / D in",
        float(Q(cost_lo, D_hi)),
        float(Q(cost_hi, D_lo)),
    )


if __name__ == "__main__":
    for exponent in (6, 13, 33):
        verify(exponent)
    print("PASS: finite p under integer interval checks on this grid and table.")
