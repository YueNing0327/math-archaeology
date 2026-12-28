"""Finite checks for a hypothetical 13-point four-flat, standard library only.

Run from the repository root: python -B kempe/curve-rank/dozen.py

Input to the argument: distinct root atoms give distinct binary rows of length
13, each pair agrees in at most six columns, the columns are distinct up to
complement, and a strictly positive row weighting balances every column.
No polynomial roots, numerical rank tests, or precomputed designs are used.

The geometric step (not a numerical test): each six-point section has affine
dimension <= 3, hence at least two linear relations among its matrices.  Each
two-term evaluation forces two coefficients to be proportional with nonzero
ratio. If the link graph of these constraints has exactly two components,
each supports one relation on its own. Three-point components are thus lines.
At an intersection of two three-point lines, the shared point must be an
endpoint on both (pencil.md). The last check leaves no possible middle point.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb, gcd


def rank(rows):
    """Rational rank by integer row elimination."""
    basis = []
    for row in rows:
        for pivot, v in basis:
            if row[pivot]:
                row = [v[pivot]*x - row[pivot]*y for x, y in zip(row, v)]
        divisor = gcd(*row)
        if divisor:
            pivot = next(i for i, x in enumerate(row) if x)
            basis.append((pivot, [x // divisor for x in row]))
    return len(basis)


def row_bounds():
    # Each of the 26 oriented bundles has the same positive weight, so no
    # one contains another. Count maximal subset chains through each bundle:
    # at least t!/binom(t,floor(t/2)) chains, and no chain is counted twice.
    # Also 4t(t-1) <= 14 floor(t^2/4) <= 7t^2/2 forces t <= 8.
    survivors = []
    for t in range(1, 9):
        if comb(t, t // 2) < 26:
            continue
        for a in range(t // 2 + 1):
            b = t - a
            lower = 7*a*b + 8*(comb(a, 2) + comb(b, 2))
            upper = 13*(t*t // 4)
            if lower > upper:
                continue
            assert lower == upper  # forces every row distance and every column split
            gram = [[13 if i == j else -3 if (i < a) == (j < a) else -1
                     for j in range(t)] for i in range(t)]
            r = rank(gram)
            survivors.append((t, a, b, r))
            if r < t:
                assert r == t - 1 and all(sum(row) == 0 for row in gram)
    assert survivors == [(7, 3, 4, 7), (8, 4, 4, 7)]
    print("Rows (atoms, parity sizes, Gram rank):", survivors)
    # The balancing weight is a nonzero kernel vector: only t=8 survives,
    # and all eight atoms have the same weight.


def components(links):
    graph = defaultdict(set)
    for i, j in links:
        graph[i].add(j)
        graph[j].add(i)
    todo = set(graph)
    while todo:
        start = todo.pop()
        group, stack = {start}, [start]
        while stack:
            for v in graph[stack.pop()] & todo:
                todo.remove(v)
                group.add(v)
                stack.append(v)
        yield frozenset(group)


def relation_classes(edges):
    """Map a pair of atoms to the six-section columns nonzero on that pair.

    An edge represents the two selected atoms besides the fixed pair. A
    column evaluates nontrivially on (x,y) precisely when the two atoms are
    separated. Test the six atom pairs that themselves occur as edges.
    """
    links = []
    for x, y in edges:
        nonzero = [j for j, edge in enumerate(edges) if (x in edge) != (y in edge)]
        assert len(nonzero) == 2
        links.append(nonzero)
    classes = tuple(components(links))
    assert sorted(map(len, classes)) == [3, 3]
    return classes


def graph_bounds():
    counts = Counter()
    for edges in combinations(combinations(range(6), 2), 6):
        degrees = Counter(v for edge in edges for v in edge)
        if len(degrees) != 6 or set(degrees.values()) != {2}:
            continue
        graph_type = tuple(sorted(map(len, components(edges))))
        counts[graph_type] += 1
        relation_classes(edges)
    assert counts == {(6,): 60, (3, 3): 10}
    print("Labelled two-regular section graphs:", dict(counts), "; all force 3 + 3.")


ATOMS = tuple(range(8))
A, B = ATOMS[:4], ATOMS[4:]
PAIRS = tuple(combinations(ATOMS, 2))
CROSS = tuple(product(A, B))


def together(column, i, j):
    return bool(column & (1 << i)) == bool(column & (1 << j))


def balanced_designs():
    """All unordered sets of columns, for labelled atoms and fixed parity cut.

    Orient each balanced column to contain atom 0. Pack 28 agreement counts
    as base-16 digits. No carries are possible when adding <= 13 columns.
    Match two partial sums, rather than scanning binom(35,13) choices.
    """
    groups = defaultdict(list)
    score = {}
    for tail in combinations(ATOMS[1:], 3):
        col = 1 + sum(1 << j for j in tail)
        k = (col & 15).bit_count()
        kind = min(k, 4 - k)
        groups[kind].append(col)
        score[col] = sum(1 << (4*i) for i, (a, b) in enumerate(PAIRS) if together(col, a, b))
        assert sum(together(col, a, b) for a, b in CROSS) == 2*k*(4-k)
    assert [len(groups[i]) for i in range(3)] == [1, 16, 18]
    target = sum((6 if pair in CROSS else 5) << (4*j) for j, pair in enumerate(PAIRS))
    for n0, n1 in product(range(2), range(14)):
        n2 = 13 - n0 - n1
        if n2 < 0 or 6*n1 + 8*n2 != 16*6:
            continue
        first = defaultdict(list)
        for singles in combinations(groups[1], n1):
            block = tuple(groups[0][:n0]) + singles
            first[sum(score[c] for c in block)].append(block)
        for doubles in combinations(groups[2], n2):
            need = target - sum(score[c] for c in doubles)
            for block in first.get(need, ()):
                yield (n0, n1, n2), block + doubles


def forced_lines(columns):
    assert len(set(columns)) == 13 and all(c & 1 and c.bit_count() == 4 for c in columns)
    for i, j in PAIRS:
        assert sum(together(c, i, j) for c in columns) == (6 if (i, j) in CROSS else 5)

    uses = defaultdict(set)
    for i, j in CROSS:
        section = [s for s, c in enumerate(columns) if together(c, i, j)]
        assert len(section) == 6
        edges = [tuple(v for v in ATOMS if v not in (i, j) and together(columns[s], i, v))
                 for s in section]
        assert len(set(edges)) == 6 and all(len(edge) == 2 for edge in edges)
        assert Counter(v for e in edges for v in e) == {v: 2 for v in ATOMS if v not in (i, j)}
        for cls in relation_classes(edges):
            line = frozenset(section[k] for k in cls)
            uses[line].add((i, j))

    assert sum(map(len, uses.values())) == 32
    for line, supporting_pairs in uses.items():
        # A three-pairing line gives four blocks of two atoms. Check this
        # directly; count only pairs agreeing throughout all three columns.
        profiles = [tuple((columns[s] >> i) & 1 for s in sorted(line)) for i in ATOMS]
        assert sorted(Counter(profiles).values()) == [2, 2, 2, 2]
        same = {(i, j) for i, j in PAIRS if profiles[i] == profiles[j]}
        assert len(same) == 4 and supporting_pairs <= same
    assert len(uses) >= 8 and 2*len(uses) > 3*(13 - len(uses))

    # A local contradiction is already enough: every used column belongs
    # to >= 6 cross-pair sections, while one line handles <= 4 sections.
    degrees = Counter(s for line in uses for s in line)
    for s in degrees:
        covered = set().union(*(pairs for line, pairs in uses.items() if s in line))
        assert covered == {(i, j) for i, j in CROSS if together(columns[s], i, j)}
        assert len(covered) >= 6 and degrees[s] >= 2
    assert all(not any(degrees[s] == 1 for s in line) for line in uses)
    return len(uses), tuple(sorted(Counter(degrees.values()).items()))


def main():
    row_bounds()
    graph_bounds()
    census = Counter()
    distinct = set()
    for kinds, columns in balanced_designs():
        key = frozenset(columns)
        assert key not in distinct
        distinct.add(key)
        count, incidence = forced_lines(columns)
        census[kinds, count, incidence] += 1
    assert census == {
        ((1, 0, 12), 8, ((2, 12),)): 6,
        ((0, 4, 9), 11, ((2, 6), (3, 7))): 48,
    }
    for (kinds, count, incidence), total in sorted(census.items()):
        print(f"{total} designs: column types {kinds}, {count} forced lines,"
              f" nonzero line-degree histogram {dict(incidence)}.")
    print(f"{len(distinct)} labelled designs; no forced line admits a middle point.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    main()
