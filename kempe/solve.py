"""Exact planner for the oriented Kempe angle model (see return-law.md).

Inputs: one or more integer frequency rows, already combined (no cancellations).
Optional loop rows generate the allowed input windings. No packages needed.
Example: python -B kempe/solve.py --target 1 1 0 --target 0 1 1 --loop 1 1 1
"""
import argparse
import json
from functools import lru_cache


def binary_rank(words):
    pivots = {}
    for value in words:
        while value:
            i = value.bit_length()
            if i not in pivots:
                pivots[i] = value
                break
            value ^= pivots[i]
    return len(pivots)


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def odd_mask(row):
    return sum((x % 2) << i for i, x in enumerate((1-sum(row), *row)))


def signatures(n, loops):
    if loops is None:
        return [0] + [1 << i for i in range(n)]
    return [0] + [sum((row[i] % 2) << j for j, row in enumerate(loops))
                  for i in range(n)]


def tree(groups):
    for mask in groups:
        nodes = members(mask)
        root = next(nodes)
        for other in nodes:
            yield root, other


def costs(groups, columns):
    return (binary_rank(columns[i] ^ columns[j] for i, j in tree(groups)),
            len(columns) - len(groups))


def optimal_groups(targets, columns):
    """Branch on the smallest violated odd list. Ties prefer fewer half angles."""
    masks = sorted(set(map(odd_mask, targets)))
    masks = [m for m in masks if m.bit_count() > 1]

    @lru_cache(None)
    def search(groups):
        conflict = None
        for mask in masks:
            odd = [block for block in groups if (block & mask).bit_count() % 2]
            if len(odd) > 1 and (conflict is None or len(odd) < len(conflict)):
                conflict = odd
                if len(odd) == 3:
                    break
        if conflict is None:
            return (*costs(groups, columns), groups)
        # The first odd block must either pair with another odd block, or
        # survive alone; in the latter case two OTHER odd blocks must merge.
        # Thus one of the first two is necessarily in a merged pair.
        best = None
        for index in (0, 1):
            a = conflict[index]
            for b in conflict[index+1:]:
                merged = tuple(sorted([m for m in groups if m not in (a, b)] + [a | b]))
                if best and costs(merged, columns) > best[:2]:
                    continue  # Neither cost can decrease when merging more blocks.
                candidate = search(merged)
                if best is None or candidate < best:
                    best = candidate
        return best

    answer = search(tuple(1 << i for i in range(len(columns))))
    search.cache_clear()
    return answer


def recipe(row, groups):
    """Produce a compressed, directly executable sequence of double reflections."""
    mask = odd_mask(row)
    block, = [m for m in groups if (m & mask).bit_count() % 2]
    start = next(members(block))
    remaining = [1-sum(row), *row]
    remaining[start] -= 1
    paired = []
    for root, other in tree(groups):
        if remaining[other] % 2:
            paired.append([root, other])
            remaining[root] -= 1
            remaining[other] -= 1
    if any(x % 2 for x in remaining):
        raise AssertionError("unmatched frequency")
    return dict(target=list(row), start=start, add_pair=paired,
                add_twice=[[i, x//2] for i, x in enumerate(remaining) if i and x])


def plan(targets, loops=None):
    targets = [tuple(row) for row in targets]
    if loops is not None:
        loops = [tuple(row) for row in loops]
    if not targets or not targets[0]:
        raise ValueError("At least one nonempty frequency row is required.")
    n = len(targets[0])
    for row in targets + (loops or []):
        if len(row) != n or not all(type(x) is int for x in row):
            raise ValueError("All rows must have the same length and contain only integers.")
    columns = signatures(n, loops)
    selected, unrestricted, groups = optimal_groups(targets, columns)
    return dict(min_return_states=1 << selected,
                full_states_for_this_plan=1 << unrestricted,
                groups=[list(members(m)) for m in groups],
                half_axes=list(tree(groups)),
                recipes=[recipe(row, groups) for row in targets])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", action="append", nargs="+", type=int, required=True)
    parser.add_argument("--loop", action="append", nargs="+", type=int)
    args = parser.parse_args()
    try:
        print(json.dumps(plan(args.target, args.loop), indent=2))
    except ValueError as error:
        parser.error(str(error))
