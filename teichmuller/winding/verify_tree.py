"""Exact checks for the equal-depth tree ticket rule (Python 3.11+, stdlib).

Run: python -B verify_tree.py
Depths and scores are rational.  Leaf currents m = 2p are odd integers;
the score returned by solve() is the leading coefficient E_*/log(1/eps).
One witness is returned per optimal root current, NOT all tied leaf vectors.
The independent exhaustive tests below are finite checks, not a proof.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, product
from math import lcm


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


@dataclass(frozen=True)
class Node:
    depth: Q
    children: tuple["Node", ...] = ()
    label: str = ""


def leaf(label):
    return Node(Q(1), label=str(label))


def branch(depth, *children):
    return Node(Q(depth), tuple(children))


def tickets(node):
    """Merge sorted child lists after adding edge length times signed rank."""
    if not node.children:
        require(node.depth == 1 and node.label, "leaves must be named at depth 1")
        return [(Q(0), node.label)]
    merged = []
    for child in node.children:
        length = child.depth - node.depth
        require(length > 0, "contract zero edges; depths must increase")
        row = tickets(child)
        n = len(row)
        for j, (value, label) in enumerate(row, 1):
            merged.append((value + length * (2*j - n - 1), label))
    return sorted(merged)  # tie-break by name, only to choose a representative


def prefix(row, cut):
    return {label: (1 if i < cut else -1) for i, (_, label) in enumerate(row)}


def solve(root):
    """Return (optimal coefficient, {root current: {leaf: doubled bias}})."""
    require(root.depth == 0, "root depth must be zero")
    row = tickets(root)
    require(len({label for _, label in row}) == len(row), "duplicate leaf name")
    # Keep ranks of out-of-window tickets even though their clipped gaps vanish.
    points = [Q(-1)] + [min(Q(1), max(Q(-1), x)) for x, _ in row] + [Q(1)]
    gaps = [b-a for a, b in zip(points, points[1:])]
    largest = max(gaps)
    witnesses = {2*i-len(row): prefix(row, i)
                 for i, gap in enumerate(gaps) if gap == largest}
    return (2-largest)/4, witnesses


def potential_matrix(root):
    """Independent path calculation: A_ij is the last common depth."""
    paths = {}

    def visit(node, ancestors):
        if not node.children:
            paths[node.label] = ancestors + (node,)
        for child in node.children:
            visit(child, ancestors + (node,))

    visit(root, ())
    labels = sorted(paths)
    rows = [[max(v.depth for v, w in zip(paths[i], paths[j]) if v is w)
             for j in labels] for i in labels]
    terminal = [1 - paths[i][-2].depth for i in labels]
    # Clear denominators once, so even the exhaustive checker uses exact values.
    scale = lcm(*(x.denominator for row in rows for x in row),
                *(x.denominator for x in terminal))
    return (labels, scale, [[int(x*scale) for x in row] for row in rows],
            [int(x*scale) for x in terminal])


def potentials(matrix, currents):
    return [sum(a*m for a, m in zip(row, currents)) for row in matrix]


def span(matrix, currents):
    values = [0] + potentials(matrix, currents)
    return max(values) - min(values)


@dataclass(frozen=True)
class Check:
    score: Q
    totals: tuple[int, ...]
    binary_ties: int
    odd_ties: int
    odd_vectors: int


def exhaustive(root):
    """Check all odd vectors that can tie or beat the best binary assignment."""
    score, witnesses = solve(root)
    names, scale, matrix, terminal = potential_matrix(root)
    n = len(names)
    row = tickets(root)
    # At each prefix the last flipped leaf and the next leaf give the extrema,
    # unless the root 0 is more extreme. Check this even for nonwinning cuts.
    for j in range(n + 1):
        signs = prefix(row, j)
        voltages = [0] + potentials(matrix, [signs[i] for i in names])
        lo = min(Q(0), row[j][0]-1) if j < n else Q(0)
        hi = max(Q(0), row[j-1][0]+1) if j else Q(0)
        require((min(voltages), max(voltages)) == (lo*scale, hi*scale),
                ("prefix extrema", root, j, voltages, lo, hi))

    binary_spans = [span(matrix, signs) for signs in product((-1, 1), repeat=n)]
    upper = min(binary_spans)
    # All internal voltages are weighted averages of their neighbors. Hence
    # |m_i| times its terminal length cannot exceed the full voltage range.
    # This upper bound comes from binary enumeration, NOT from the ticket rule.
    bounds = [upper // length for length in terminal]
    choices = [tuple(v for v in range(-b, b+1) if v % 2) for b in bounds]
    best, totals, count, checked = upper, set(), 0, 0
    for vector in product(*choices):
        checked += 1
        width = span(matrix, vector)
        if width < best:
            best, totals, count = width, set(), 0
        if width == best:
            totals.add(sum(vector))
            count += 1
    require(score == Q(best, 4*scale), ("wrong score", root, score, best, scale))
    require(set(witnesses) == totals, ("wrong root currents", root, witnesses, totals))
    for total, signs in witnesses.items():
        require(set(signs) == set(names) and sum(signs.values()) == total
                and span(matrix, [signs[i] for i in names]) == best,
                ("bad witness", root, total, signs))
    return Check(score, tuple(sorted(totals)), binary_spans.count(best), count, checked)


def grid_trees(n, denominator=4):
    """All labeled ultrametric depth arrays with entries 0,1/D,...,(D-1)/D."""
    pairs = list(combinations(range(n), 2))
    triples = list(combinations(range(n), 3))
    for depths in product(range(denominator), repeat=len(pairs)):
        t = [[denominator]*n for _ in range(n)]
        for (i, j), a in zip(pairs, depths):
            t[i][j] = t[j][i] = a
        triple_values = ((t[i][j], t[i][k], t[j][k]) for i, j, k in triples)
        if any(values.count(min(values)) < 2 for values in triple_values):
            continue

        def split(group, depth):
            children = []
            left = set(group)
            while left:
                i = min(left)
                block = sorted(j for j in left if t[i][j] > depth)
                left.difference_update(block)
                if len(block) == 1:
                    children.append(leaf(i))
                else:
                    next_depth = min(t[a][b] for a, b in combinations(block, 2))
                    children.append(split(block, next_depth))
            return branch(Q(depth, denominator), *children)

        root = split(range(n), 0)
        names, scale, matrix, _ = potential_matrix(root)
        require(all(matrix[i][j]*denominator == scale*t[int(a)][int(b)]
                    for i, a in enumerate(names) for j, b in enumerate(names)),
                ("depth reconstruction", depths, root))
        yield root


def ten_holes(alpha, beta, gamma=Q(0), other=None):
    """First three pairs at beta, last two at other; the groups meet at gamma."""
    if other is None:
        other = beta
    require(0 <= gamma < alpha < min(beta, other) and max(beta, other) < 1,
            "invalid cluster depths")
    pairs = [branch(beta if i < 3 else other, leaf(2*i), leaf(2*i+1)) for i in range(5)]
    joint = branch(gamma, branch(alpha, *pairs[:3]), branch(alpha, *pairs[3:]))
    return joint if gamma == 0 else branch(0, joint)


def report(name, result):
    print(f"{name}: E/L={result.score}, doubled root currents={result.totals}, "
          f"optimal vectors (binary/all odd)={result.binary_ties}/{result.odd_ties}, "
          f"ticket witnesses={len(result.totals)}, odd vectors checked={result.odd_vectors}")


def main():
    for n, denominator, expected in ((1, 4, 1), (2, 4, 4), (3, 4, 22),
                                     (4, 4, 154), (5, 3, 358)):
        results = [exhaustive(root) for root in grid_trees(n, denominator)]
        require(len(results) == expected, ("grid coverage", n, denominator, len(results)))
        print(f"n={n}, 1/{denominator} depth grid: {len(results)} labeled trees, "
              f"{sum(r.odd_vectors for r in results)} odd vectors")

    # The odd-current test really does reach ties outside {-1,1}.
    star = branch(0, branch(Q(3, 4), *(leaf(i) for i in range(5))))
    result = exhaustive(star)
    require((result.score, result.totals, result.binary_ties, result.odd_ties)
            == (Q(1, 4), (-1, 1), 20, 30), result)
    report("five-leaf star at depth 3/4", result)

    beta = Q(1, 5)
    for gamma in (Q(0), Q(1, 50)):
        for combined in (Q(1, 20), Q(1, 10), Q(3, 20)):
            alpha = combined - gamma
            result = exhaustive(ten_holes(alpha, beta, gamma))
            crossing = 3*beta + 4*combined
            totals = (-10, 10) if crossing < 1 else (0,) if crossing > 1 else (-10, 0, 10)
            ties = 2 if crossing < 1 else 32 if crossing > 1 else 34
            require(result.score == min(1+beta+4*combined, 2-2*beta)/4
                    and result.totals == totals and result.odd_ties == result.binary_ties == ties,
                    ("ten-hole check", alpha, beta, gamma, result))
            report(f"ten holes gamma={gamma}, alpha={alpha}, beta={beta}", result)
    uneven = ten_holes(Q(6, 100), Q(1, 10), Q(1, 50), Q(69, 100))
    result = exhaustive(uneven)
    require((result.score, result.totals, result.binary_ties) ==
            (Q(153, 400), (-6, 6), 8), ("uneven groups", result))
    report("ten holes, unequal pair depths", result)
    print("PASS: checked exact scores, all optimal root currents and one witness per current.")


if __name__ == "__main__":
    main()
