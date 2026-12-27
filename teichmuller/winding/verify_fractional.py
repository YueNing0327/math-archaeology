"""Equal-depth tree tickets for arbitrary fractional turns. Python 3.11+, stdlib.

Run: python -B verify_fractional.py   (keep verify_tree.py alongside this file).
alpha maps leaf names to exact rational targets. The current at leaf i is
q_i = 2*(n_i-alpha_i). solve() returns E_*/L and a winding representative per
optimal total sum(n_i), not all configurations. response() is in potential units.
The independent enumeration in this file is a finite check, not a proof.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import lcm

from verify_tree import (Node, branch, grid_trees, leaf, potential_matrix,
                         potentials, require)


def tickets(root: Node, alpha):
    """Return sorted (ticket, leaf name) pairs. Whole turns are restored later."""
    def visit(node):
        if not node.children:
            require(node.depth == 1 and node.label, "leaves must be named at depth 1")
            return [(Q(0), node.label)], Q(alpha[node.label]) % 1
        merged = []
        target = Q(0)
        for child in node.children:
            length = child.depth - node.depth
            require(length > 0, "contract zero edges; depths must increase")
            row, subtotal = visit(child)
            target += subtotal
            for rank, (value, label) in enumerate(row, 1):
                merged.append((value + length*(2*rank-1-2*subtotal), label))
        return sorted(merged), target

    require(root.depth == 0, "root depth must be zero")
    row, _ = visit(root)
    require(len(row) == len(alpha) and {label for _, label in row} == set(alpha),
            "use one target per distinct leaf name")
    return row


def prefix(row, cut, alpha):
    """Actual integer windings: floor(alpha_i) plus a prefix bit."""
    return {label: Q(alpha[label])//1 + int(i < cut)
            for i, (_, label) in enumerate(row)}


def gaps(row):
    """Positive gaps (left endpoint, right endpoint, cut in the full table)."""
    points = [Q(-1)] + [min(Q(1), max(Q(-1), t)) for t, _ in row] + [Q(1)]
    return [(a, b, j) for j, (a, b) in enumerate(zip(points, points[1:])) if a < b]


def solve(root: Node, alpha):
    row = tickets(root, alpha)
    intervals = gaps(row)
    largest = max(b-a for a, b, _ in intervals)
    witnesses = {}
    for a, b, cut in intervals:
        if b-a == largest:
            windings = prefix(row, cut, alpha)
            witnesses[sum(windings.values())] = windings
    return (2-largest)/4, witnesses


def response(root: Node, alpha, center):
    """Minimum max{|center|, max_i |V_i-center|}, not divided by two."""
    x = Q(center)
    row = tickets(root, alpha)
    if abs(x) >= 1:
        return abs(x)
    distance = min(abs(x-a) for left, right, _ in gaps(row) for a in (left, right))
    return 1-distance


@dataclass(frozen=True)
class Check:
    score: Q
    totals: tuple[int, ...]
    vectors: int
    centers: int
    binary_ties: int
    total_ties: int


def exhaustive(root: Node, alpha):
    """Enumerate rigorously bounded shifted lattices using independent LCA paths."""
    names, depth_scale, matrix, terminal = potential_matrix(root)
    offsets = [Q(alpha[i]) for i in names]
    unit = lcm(*(a.denominator for a in offsets))
    numerators = [int(a*unit) for a in offsets]
    scale = unit * depth_scale  # scaled voltages are integers
    row = tickets(root, alpha)
    n = len(row)

    def charges(windings):
        return tuple(2*(windings[i]*unit-a) for i, a in zip(names, numerators))

    def extrema(vector):
        values = [0] + potentials(matrix, vector)
        return min(values), max(values)

    # Check all cuts, including those between equal or out-of-window tickets.
    for cut in range(n+1):
        vector = charges(prefix(row, cut, alpha))
        low = min(Q(0), row[cut][0]-1) if cut < n else Q(0)
        high = max(Q(0), row[cut-1][0]+1) if cut else Q(0)
        require(extrema(vector) == (scale*low, scale*high),
                ("prefix extrema", root, alpha, cut))

    # Endpoints and midpoints are the knots of the claimed piecewise-linear
    # response. On every segment the slope has absolute value 1. The true
    # minimum is 1-Lipschitz, so checking the knots also pins down each segment.
    centers = {Q(0)}
    for left, right, _ in gaps(row):
        centers.update((left, (left+right)/2, right))
    centers = sorted(centers)
    twice_x = [int(2*scale*x) for x in centers]
    require(all(z == 2*scale*x for z, x in zip(twice_x, centers)), "center scaling")

    # Independent upper bounds: no ticket scores or prefix witnesses used.
    binary = [(-2*(a % unit), 2*unit-2*(a % unit)) for a in numerators]
    ends = [extrema(v) for v in product(*binary)]
    upper = min(hi-lo for lo, hi in ends)
    radius_limit = max(min(max(z-2*lo, 2*hi-z) for lo, hi in ends) for z in twice_x)
    # For a center-optimal vector the width is at most twice its radius.
    # Internal potentials are weighted averages of neighboring potentials:
    # |q_i| times the terminal length cannot exceed the full width.
    width_limit = max(upper, radius_limit)
    choices = []
    for a, length in zip(numerators, terminal):
        bound = width_limit // (2*length)
        first, last = -((bound-a)//unit), (a+bound)//unit
        choices.append(tuple(2*(unit*j-a) for j in range(first, last+1)))

    best, totals, ties, count = upper, set(), 0, 0
    radii = [radius_limit+1] * len(centers)
    for vector in product(*choices):
        count += 1
        lo, hi = extrema(vector)
        width = hi-lo
        if width < best:
            best, totals, ties = width, set(), 0
        if width == best:
            totals.add((sum(vector)//2 + sum(numerators))//unit)
            ties += 1
        if width <= radius_limit:
            for j, z in enumerate(twice_x):
                radii[j] = min(radii[j], max(z-2*lo, 2*hi-z))

    score, witnesses = solve(root, alpha)
    require(score == Q(best, 4*scale), ("score", root, alpha, score, best, scale))
    require(set(witnesses) == totals, ("totals", root, alpha, witnesses, totals))
    for total, windings in witnesses.items():
        lo, hi = extrema(charges(windings))
        require(set(windings) == set(names) and sum(windings.values()) == total
                and hi-lo == best, ("witness", root, alpha, total, windings))
    for x, radius in zip(centers, radii):
        require(response(root, alpha, x) == Q(radius, 2*scale),
                ("center response", root, alpha, x, radius, scale))
    return Check(score, tuple(sorted(totals)), count, len(centers),
                 sum(hi-lo == best for lo, hi in ends), ties)


def hard_targets():
    """Check the explicit worst-case witnesses of fractional.md, sections 3 and 4."""
    for k in range(2, 22):
        for step in range(100):
            tau = Q(step, 100)
            kids = [leaf(i) for i in range(k)]
            root = branch(0, branch(tau, *kids)) if tau else branch(0, *kids)
            if tau <= Q(1, k+1):
                slope = (Q(1, k+1)-tau)/(1-tau)
                targets = {str(i): (1-(2*i+1-k)*slope)/2 for i in range(k)}
            elif tau <= Q(1, 2):
                targets = {str(i): Q(1, 2) for i in range(k)}
            else:
                targets = {str(i): 1/(2*(1+(k-1)*tau)) for i in range(k)}
            expected = min(Q(k, 2*k+2), max((1-tau)/2, Q(1, 4)))
            require(all(0 <= a <= 1 for a in targets.values()) and
                    solve(root, targets)[0] == expected, ("star", k, tau))
    pairs = branch(0, branch(Q(2, 5), leaf(0), leaf(2)),
                   branch(Q(2, 5), leaf(1), leaf(3)))
    targets = {str(i): Q(4-i%2, 7) for i in range(4)}
    require(solve(pairs, targets)[0] == Q(2, 5), "interleaved order")
    print("PASS: 2000 star witnesses and one interleaved four-leaf tree.")


def main():
    hard_targets()
    cases = vectors = centers = 0
    for n, depth_den, expected, target_den in (
            (1, 4, 1, 6), (2, 4, 4, 6), (3, 4, 22, 6), (4, 3, 60, 3)):
        roots = list(grid_trees(n, depth_den))
        require(len(roots) == expected, ("depth grid", n, len(roots)))
        grid = [Q(j, target_den) for j in range(target_den)]
        before = cases, vectors, centers
        for root in roots:
            for values in product(grid, repeat=n):
                result = exhaustive(root, dict(zip(map(str, range(n)), values)))
                cases += 1
                vectors += result.vectors
                centers += result.centers
        print(f"n={n}, depth 1/{depth_den}, alpha 1/{target_den}: {len(roots)} trees, "
              f"{cases-before[0]} cases, {vectors-before[1]} vectors, "
              f"{centers-before[2]} centers", flush=True)

    def example(name, tree, targets):
        nonlocal cases, vectors, centers
        alpha = {str(i): a for i, a in enumerate(targets)}
        result = exhaustive(tree, alpha)
        cases += 1
        vectors += result.vectors
        centers += result.centers
        print(name, result)
        return result, tickets(tree, alpha)

    joint = branch(0, branch(Q(1, 10), leaf(0), leaf(1), leaf(2)))
    values = (Q(2, 3), Q(1, 2), Q(1, 3))
    result, row = example("three leaves, four maximum gaps", joint, values)
    require(row == [(Q(-1, 2), "0"), (Q(0), "1"), (Q(1, 2), "2")]
            and len(gaps(row)) == 4 and all(b-a == Q(1, 2) for a, b, _ in gaps(row))
            and result.score == Q(3, 8) and result.totals == (0, 1, 2, 3), result)
    print("  gaps:", ", ".join(f"({a},{b})" for a, b, _ in gaps(row)))
    print("  total winding: 0, 1, 2, 3; doubled root current: -3, -1, 1, 3")
    shifted, shifted_row = example("integer shifts", joint, (Q(-1, 3), Q(3, 2), Q(7, 3)))
    require(shifted_row == row and shifted.score == result.score
            and shifted.totals == (2, 3, 4, 5), shifted)
    integer, _ = example("whole turns", joint, (-2, 0, 3))
    require(integer.score == 0 and integer.totals == (1,), integer)
    repeated, row = example("coincident thresholds", branch(0, leaf(0), leaf(1), leaf(2)),
                            (Q(1, 3),)*3)
    require(len({t for t, _ in row}) == 1 and repeated.score == Q(1, 6), repeated)
    star = branch(0, branch(Q(3, 4), *(leaf(i) for i in range(5))))
    extra, _ = example("nonbinary ties", star, (Q(1, 2),)*5)
    require((extra.binary_ties, extra.total_ties) == (20, 30), extra)
    print(f"PASS: {cases} cases, {vectors} integer winding vectors, {centers} centers; "
          "prefix extrema, scores, all optimal winding totals and representatives.")


if __name__ == "__main__":
    main()
