"""Maximum filling at fixed projections and nonincreasing bad-line sets.

The binary survey tests the envelope with the 1 -> 2 fee omitted. On binary
lines a nonempty prefix already contains the low cell, so no further deletion
can propagate. A separate three-cell example exercises the propagation step.
"""

from verify_hole_budget import AXES, Grid, integral


def classify(grid, occupied):
    """Column masks of the original empty, nonempty prefix and bad lines."""
    empty, good, bad = [], [], []
    for lines in grid.lines:
        absent = prefix = broken = 0
        for line, prefixes in lines:
            part = occupied & line
            if not part:
                absent |= line
            elif part in prefixes:
                prefix |= line
            else:
                broken |= line
        empty.append(absent)
        good.append(prefix)
        bad.append(broken)
    return empty, good, bad


def maximal_fill(grid, empty, good):
    candidate = grid.full & ~(empty[0] | empty[1] | empty[2] | empty[3])
    rounds = 0
    while True:
        remove = 0
        for i in AXES:
            for line, _ in grid.lines[i]:
                gaps = line & good[i] & ~candidate
                if gaps:
                    # Lexicographic bit indices increase along each line.
                    first_gap = gaps & -gaps
                    remove |= line & ~(first_gap - 1)
        if not remove & candidate:
            return candidate, rounds
        candidate &= ~remove
        rounds += 1


def check_structure(grid, occupied):
    empty, good, bad = classify(grid, occupied)
    filled, rounds = maximal_fill(grid, empty, good)
    final_empty, final_good, final_bad = classify(grid, filled)
    if (occupied & ~filled or final_empty != empty
            or any(final_bad[i] & ~bad[i] for i in AXES)):
        raise ArithmeticError(("line constraints", hex(occupied), hex(filled)))
    if maximal_fill(grid, final_empty, final_good)[0] != filled:
        raise ArithmeticError(("idempotence", hex(occupied)))

    # Independent maximality certificate: every omitted cell has a strictly
    # descending path along original good lines to a forced-empty cell.
    # Predecessors precede the current point in lexicographic order.
    forced = empty[0] | empty[1] | empty[2] | empty[3]
    for point, bit in grid.bits.items():
        if bit & (filled | forced):
            continue
        for i in AXES:
            if point[i] and bit & good[i]:
                lower = point[:i] + (point[i] - 1,) + point[i+1:]
                if grid.bits[lower] & forced:
                    forced |= bit
                    break
        else:
            raise ArithmeticError(("no descending path", hex(occupied), point))
    return filled, rounds, bad[1]


def survey_binary():
    grid = Grid((1, 1))
    images, balances = [], []
    for occupied in range(grid.full + 1):
        filled, rounds, bad_second = check_structure(grid, occupied)
        if rounds:
            raise ArithmeticError(("unexpected binary propagation", hex(occupied)))
        images.append(filled)
        # Grid.check returns the balance after all four envelope fees.
        four_fee_balance = grid.check(occupied)[4]
        omitted_fee = integral(bad_second & ~occupied, grid.greater[0])
        balances.append(four_fee_balance + omitted_fee)
    for occupied, filled in enumerate(images):
        increase = integral(filled & ~occupied, grid.volume)
        if balances[occupied] < balances[filled] + increase:
            raise ArithmeticError(("envelope inequality", hex(occupied), hex(filled)))
    print("Binary masks:", len(images), "distinct maximal fillings:", len(set(images)),
          "strictly enlarged:", sum(s != p for s, p in enumerate(images)))


def check_propagation():
    grid = Grid((1, 1, 1))
    holes = [(i, 1, 1, 0) for i in range(3)] + [(0, 2, 1, 0), (0, 2, 2, 0)]
    expected = grid.full ^ sum(grid.bits[p] for p in holes)
    occupied = expected ^ grid.bits[2, 0, 2, 2]
    filled, rounds, _ = check_structure(grid, occupied)
    if filled != expected or rounds != 2:
        raise ArithmeticError(("two-step propagation", hex(filled), rounds))
    print("Three-cell structure check: deletion rounds:", rounds)


if __name__ == "__main__":
    survey_binary()
    check_propagation()
