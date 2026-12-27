"""Exact finite checks for the four-cycle hole budget (standard library only).

Ordinary volumes and wall integrals use denominator D = 2*N**4, N = sum(widths).
Weighted squares and Omega use 12*N*D. Coordinates use the same subdivision
on each axis. Cell bits are in lexicographic order.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import accumulate, permutations, product
from math import prod
from random import Random


AXES = range(4)


def weighted_masks(cells):
    """Group disjoint cell bits of equal weight to integrate by population counts."""
    groups = defaultdict(int)
    for bit, weight in cells:
        if weight:
            groups[weight] |= bit
    return tuple(groups.items())


def integral(mask, groups):
    return sum(weight * (mask & bits).bit_count() for weight, bits in groups)


def check_pointwise_bound():
    """For Omega <= 3 O, even replace all descending d_i by 1."""
    for empty in product((0, 1), repeat=4):
        opposite = empty[0]*empty[2] + empty[1]*empty[3]
        for x in permutations(AXES):
            terms = 0
            for i in AXES:
                k, l, j = (i-2) % 4, (i-1) % 4, (i+1) % 4
                if x[k] < x[l]:
                    terms += empty[i] and empty[j] and x[i] < x[j] and (empty[k] or empty[l])
                else:
                    terms += empty[j] and empty[l]
            if terms > 3*opposite:
                raise ArithmeticError(("pointwise Omega", empty, x, terms))


class Grid:
    def __init__(self, widths):
        indices = range(len(widths))
        left = tuple(accumulate(widths, initial=0))
        self.denominator = 2 * sum(widths)**4
        self.scale = 12 * sum(widths)
        self.bits = {point: 1 << n for n, point in enumerate(product(indices, repeat=4))}
        self.full = (1 << len(self.bits)) - 1
        masses = {point: prod(widths[t] for t in point) for point in self.bits}
        self.volume = weighted_masks((bit, 2 * masses[p]) for p, bit in self.bits.items())
        self.less, self.greater, self.double_ascent = [], [], []
        self.lines, self.base_rows = [], []
        for i in AXES:
            j = (i + 1) % 4
            k, l = (i-2) % 4, (i-1) % 4
            # On a same-index square the strict comparison cuts its area in half.
            self.less.append(weighted_masks(
                (bit, masses[p] * ((p[i] < p[j]) + (p[i] <= p[j])))
                for p, bit in self.bits.items()))
            self.greater.append(weighted_masks(
                (bit, masses[p] * ((p[i] > p[j]) + (p[i] >= p[j])))
                for p, bit in self.bits.items()))
            # The comparisons involve disjoint coordinates: multiply the
            # probabilities even when both pairs lie in diagonal cells (2*D).
            self.double_ascent.append(weighted_masks(
                (bit, masses[p] * ((p[i] < p[j]) + (p[i] <= p[j]))
                                * ((p[k] < p[l]) + (p[k] <= p[l])))
                for p, bit in self.bits.items()))
            lines, rows = [], []
            for p in self.bits:
                if p[i]:
                    continue
                line = [self.bits[p[:i] + (t,) + p[i+1:]] for t in indices]
                lines.append((sum(line), set(accumulate(line, initial=0))))
                if p[j]:
                    continue
                # On the i-base take the representative i=0, once, without
                # multiplying by an i-width. The two other coordinates are fixed.
                area = prod(widths[p[t]] for t in AXES if t not in (i, j))
                row = [self.bits[p[:j] + (t,) + p[j+1:]] for t in indices]
                prefixes = set(accumulate(row, initial=0))
                plane = sum(bit for q, bit in self.bits.items() if q[k] == p[k] and q[l] == p[l])
                wall, half_square, lengths = {}, {}, {}
                for flags in product((0, 1), repeat=len(row)):
                    selected = [t for t in indices if flags[t]]
                    key = sum(row[t] for t in selected)
                    length = sum(widths[t] for t in selected)
                    lengths[key] = length
                    # Direct B_j(U) = integral_U (x_j + length/2).
                    wall[key] = area * sum(widths[t] * (2*left[t] + widths[t] + length)
                                           for t in selected)
                    half_square[key] = area * length**2
                # W*d^2 relative to d^2/2 is 1 - E[z * 1(z>w)]/2.
                # On a diagonal cell, z>w has probability 1/2 and conditional
                # mean z = (left + 2*width/3)/N. The pure edge is handled later.
                start, width = left[p[k]], widths[p[k]]
                factor = self.scale
                if p[k] > p[l]:
                    factor -= 3*(2*start + width)
                elif p[k] == p[l]:
                    factor -= 3*start + 2*width
                rows.append((sum(row), prefixes, wall, half_square, factor, plane, lengths))
            self.lines.append(lines)
            self.base_rows.append(rows)

    def check(self, occupied, witness=False):
        holes = self.full ^ occupied
        empty, bad, primary, secondary, squares = [], [], [], [], []
        retained_squares, plane_lengths = [], []
        nonprefix = False
        for i in AXES:
            empty_lines = bad_lines = 0
            for line, prefixes in self.lines[i]:
                section = occupied & line
                if not section:
                    empty_lines |= line
                elif section not in prefixes:
                    bad_lines |= line
            empty.append(empty_lines)
            bad.append(bad_lines)
            first = second = square = retained = 0
            slices = []
            for row, prefixes, wall, half_square, factor, plane, lengths in self.base_rows[i]:
                projection = row & ~empty_lines
                nonprefix |= projection not in prefixes
                first += wall[projection]
                second += wall[row & bad_lines]
                term = half_square[row & empty_lines]
                square += term
                retained += factor * term
                if term:
                    slices.append((plane, lengths[row & empty_lines]))
            primary.append(first)
            secondary.append(second)
            squares.append(square)
            retained_squares.append(retained)
            plane_lengths.append(slices)

        opposite = sum(integral(empty[i] & empty[i+2], self.volume) for i in (0, 1))
        adjacent = any(empty[i] & empty[(i+1) % 4] for i in AXES)
        volume = integral(occupied, self.volume)
        fees = [integral(holes & bad[l], self.greater[l-1]) for l in AXES]
        balance = sum(primary) + sum(secondary) - 4*volume - sum(fees)
        uncovered = holes & ~(empty[0] | empty[1] | empty[2] | empty[3])
        brackets = []
        omega = 0
        for i in AXES:
            k, l, j = (i-2) % 4, (i-1) % 4, (i+1) % 4
            loss = integral(empty[i] & empty[j], self.less[i])
            first = integral(holes & ~(empty[k] | empty[l]), self.less[k])
            second = integral(holes & ~(empty[l] | bad[l]), self.greater[k])
            brackets.append(squares[i] - loss + first + second + secondary[l])
            conflict = empty[i] & empty[j] & (empty[k] | empty[l])
            ascent = (self.scale // 2) * integral(conflict, self.double_ascent[i])
            collision = empty[j] & empty[l]
            descent = 12 * sum(length * integral(collision & plane, self.greater[k])
                               for plane, length in plane_lengths[i] if collision & plane)
            omega += ascent + descent
            residual = integral(uncovered, self.less[k])
            available = self.scale * (brackets[i] - residual) + ascent + descent
            if available < retained_squares[i]:
                raise ArithmeticError(("weighted square", hex(occupied), i))
            if k == 0:  # Target (7) omits the 1 -> 2 fee and keeps W_i = 1/2.
                retained_squares[i] = self.scale * squares[i]
                if available + self.scale * fees[l] < retained_squares[i]:
                    raise ArithmeticError(("pure edge", hex(occupied), i))
        if balance != sum(brackets):
            raise ArithmeticError((hex(occupied), balance, brackets, opposite))
        if omega > 3 * self.scale * opposite:
            raise ArithmeticError(("Omega > 3 O", hex(occupied), omega, opposite))
        lower = self.scale * integral(uncovered, self.volume) + sum(retained_squares)
        hole_squared = (self.denominator - volume)**2
        if self.scale * (balance + fees[1]) < lower - omega:
            raise ArithmeticError(("first bound in (7)", hex(occupied)))
        if 12 * self.denominator * lower < self.scale * hole_squared:
            raise ArithmeticError(("h^2/12", hex(occupied)))
        if not opposite and 12 * self.denominator * balance < hole_squared:
            raise ArithmeticError(("four-fee stability", hex(occupied)))
        if witness:
            if opposite or not (adjacent and nonprefix and sum(fees)):
                raise ArithmeticError("Witness conditions failed")
            for name, values in (("V", [volume]), ("primary", primary),
                                 ("secondary", secondary), ("fees", fees),
                                 ("brackets", brackets), ("balance", [balance])):
                print(name, *(Fraction(x, self.denominator) for x in values))
        tests = (lower >= omega,
                 self.scale * hole_squared >= 12 * self.denominator * omega,
                 hole_squared >= 36 * self.denominator * opposite)
        return not opposite, adjacent, nonprefix, bool(sum(fees)), balance, tests


def survey(widths, samples=None):
    grid = Grid(widths)
    if samples is None:
        masks = range(grid.full + 1)
    else:
        random = Random(20261227)
        masks = (random.getrandbits(len(grid.bits)) for _ in range(samples))
    counts = Counter()
    for occupied in masks:
        eligible, adjacent, nonprefix, positive_fee, balance, tests = grid.check(occupied)
        counts["tested"] += 1
        counts["no opposite"] += eligible
        counts["also adjacent"] += eligible and adjacent
        counts["also nonprefix and fee"] += eligible and adjacent and nonprefix and positive_fee
        counts["eligible equality"] += eligible and balance == 0
        counts["negative outside hypothesis"] += not eligible and balance < 0
        for label, passed in zip(("weighted >= Omega", "h^2 >= 12 Omega", "h^2 >= 36 O"), tests):
            counts["additional: " + label] += not eligible and passed
    print(widths, dict(counts))
    return grid


if __name__ == "__main__":
    check_pointwise_bound()
    binary = survey((1, 1))
    survey((1, 2, 4), samples=8192)
    missing = ((0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0))
    print("Binary witness, H =", missing)
    binary.check(binary.full ^ sum(binary.bits[p] for p in missing), witness=True)

    # Unlike the actual angle kernel, the envelope also charges trailing gaps.
    # It can fail without the opposite-pair exclusion, even for a single box:
    # S = (0,1) x (1/8,5/32) x (0,1/8)^2.
    thin = Grid((4, 1, 27))
    occupied = sum(thin.bits[i, 1, 0, 0] for i in range(3))
    eligible, _, _, _, balance, _ = thin.check(occupied)
    ratio = Fraction(balance, integral(occupied, thin.volume))
    if eligible or ratio != Fraction(-127, 64):
        raise ArithmeticError((eligible, ratio))
    print("Outside hypothesis: thin box, envelope balance / V =", ratio)
