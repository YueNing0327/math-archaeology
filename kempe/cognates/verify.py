"""Kempe's two-terminal arms: exact checks, or pass one a,b per arm."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd, isqrt, lcm
import sys


def travel_graph(arms):
    if not arms or any(min(a, b) <= 0 for a, b in arms):
        raise ValueError("Use at least one arm with positive lengths.")
    edges = [((a-b)**2, (a+b)**2) for a, b in arms]
    low = max(left for left, right in edges)
    high = min(right for left, right in edges)
    if low >= high:
        raise ValueError("No common open stroke.")
    fixed = fixed_arms(edges, low, high)
    return edges, low, high, fixed


def fixed_arms(edges, low, high):
    return [(i, e) for i, e in enumerate(edges) if e[0] < low and e[1] > high]


def shortest_cycle(edges):
    """Delete one edge at a time; BFS back to its other end (parallel edges OK)."""
    adjacency = defaultdict(list)
    for index, (left, right) in enumerate(edges):
        adjacency[left].append((right, index))
        adjacency[right].append((left, index))
    best = None
    for removed, (start, end) in enumerate(edges):
        queue = deque([(start, [removed])])
        visited = {start}
        while queue:
            node, path = queue.popleft()
            if node == end:
                if best is None or len(path) < len(best):
                    best = path
                break
            for new, index in adjacency[node]:
                if index != removed and new not in visited:
                    visited.add(new)
                    queue.append((new, path + [index]))
    return best


def degrees(edges):
    cycle = shortest_cycle(edges)
    if not cycle:
        return (None, None)
    return len(cycle) // 2, (len(cycle)+3) // 4


def nonforest_edges(edges):
    """These are the only signs to set independently for an all-degree test."""
    roots = {v: v for edge in edges for v in edge}

    def root(v):
        while roots[v] != v:
            v = roots[v]
        return v

    extra = []
    for i, (a, b) in enumerate(edges):
        u, v = root(a), root(b)
        if u == v:
            extra.append(i)
        else:
            roots[u] = v
    return extra


def relation_counts(edges):
    """Same-side, consistent arm orientation, no repeated interval."""
    assert len(set(edges)) == len(edges)
    neighbors = defaultdict(set)
    for left, right in edges:
        neighbors[left].add(right)
        neighbors[right].add(left)
    counts = [len(neighbors[a] & neighbors[b]) for a, b in combinations(neighbors, 2)]
    return sum(comb(k, 2) for k in counts) // 2, sum(max(k-2, 0) for k in counts)


def first_collision(edges, toggles=()):
    """Enumerate every squarefree monomial, without finding cycles."""
    buckets = defaultdict(list)
    toggles = set(toggles)
    first_height = first_distance = None
    for size in range(len(edges)+1):
        for subset in combinations(range(len(edges)), size):
            multiplicities = Counter(v for i in subset for v in edges[i])
            odd = frozenset(v for v, degree in multiplicities.items() if degree % 2)
            bucket = buckets[odd, frozenset(toggles.intersection(subset))]
            if bucket and first_height is None:
                first_height = size
            if size % 2 == 0 and any(k % 2 == 0 for k in bucket) and first_distance is None:
                first_distance = size // 2
            bucket.append(size)
    remaining = [e for i, e in enumerate(edges) if i not in toggles]
    assert set(map(len, buckets.values())) == {2**len(nonforest_edges(remaining))}
    return first_height, first_distance


def multiply(first, second):
    return [sum(first[j]*second[k-j] for j in range(k+1)) for k in range(len(first))]


def distance_series(edges, order):
    """Coordinates directly, not the proposed dimension formula. Return 4*x*D."""
    center = 65**2
    slope = 4*lcm(*(abs(endpoint-center) for edge in edges for endpoint in edge))
    columns = []
    for lower, upper in edges:
        delta = isqrt(lower*upper)
        assert delta**2 == lower*upper
        square = (center-lower)*(upper-center)
        y = [isqrt(square)]
        assert y[0] > 0 and y[0]**2 == square
        # q has a quadratic term: reconstruct its square root by coefficient matching.
        for n in range(1, order+1):
            target = {1: slope*(upper+lower-2*center), 2: -slope**2}.get(n, 0)
            target -= sum(y[j]*y[n-j] for j in range(1, n))
            value, remainder = divmod(target, 2*y[0])
            assert remainder == 0
            y.append(value)
        columns.append((delta, y))
    result = {}
    for i, j in combinations(range(len(edges)), 2):
        u, v = columns[i], columns[j]
        difference = [a-b for a, b in zip(u[1], v[1])]
        square = multiply(difference, difference)
        square[0] += (u[0]-v[0])**2
        result[i, j] = square
    return result


def exact_rank(vectors):
    """Integer elimination with primitive rows; no numerical tolerance."""
    basis = {}
    for row in vectors:
        for index in range(len(row)):
            value = row[index]
            if not value:
                continue
            if index not in basis:
                basis[index] = row
                break
            pivot = basis[index]
            row = [a*pivot[index]-b*value for a, b in zip(row, pivot)]
            divisor = gcd(*row)
            if not divisor:
                break
            row = [v // divisor for v in row]
    return len(basis)


def verify():
    arms = [(5, 4), (6, 5), (6, 3), (7, 4)]
    edges, low, high, fixed = travel_graph(arms)
    assert (low, high, fixed) == (9, 81, [(1, (1, 121))])
    assert degrees(edges) == (2, 1)
    _, low, high, fixed = travel_graph(arms+[(6, 1)])
    assert (low, high) == (25, 49) and [e for _, e in fixed] == edges
    assert degrees([(1, 9)]*2) == (1, 1)
    assert degrees([(i, 20+i) for i in range(5)] +
                   [(i, 20+(i+1)%5) for i in range(5)]) == (5, 3)
    x = 36
    def scaled_chord(i, j):
        def position(k):
            a, b = arms[k]
            z = x+a*a-b*b
            return z, 4*x*a*a-z*z
        u, p = position(i)
        v, q = position(j)
        return (u-v)**2+p+q, p*q
    assert scaled_chord(0, 3) == scaled_chord(1, 2) == (4446, 45**2*1785)
    arms.extend([(7, 6), (8, 5)])
    assert relation_counts(travel_graph(arms)[0]) == (3, 1)
    terms = [scaled_chord(i, j) for i, j in ((0, 2), (1, 3), (4, 5))]
    coefficients = [6, -11, 5]
    assert sum(c*rational for c, (rational, _) in zip(coefficients, terms)) == 0
    assert sum(c*(u-x) for c, u in zip(coefficients, (81, 121, 169))) == 0
    assert all(sq == (x-1)*(x-9)*(u-x)**2 for (_, sq), u in zip(terms, (81, 121, 169)))
    grid = list(product((16**2, 25**2, 33**2), (97**2, 169**2, 425**2)))
    data = distance_series(grid, order=36)
    checked = 0
    for size in range(1, 10):
        for chosen in combinations(range(9), size):
            example = [grid[i] for i in chosen]
            fixed = fixed_arms(example, max(a for a, b in example), min(b for a, b in example))
            movable = set(range(size)) - {i for i, _ in fixed}
            assert degrees(example) == first_collision(example)
            assert degrees([e for _, e in fixed]) == first_collision(example, movable)
            expected = comb(size, 2)-sum(relation_counts(example))
            actual = exact_rank(data[pair] for pair in combinations(chosen, 2))
            assert expected == actual, (example, expected, actual)
            checked += 1
    print(f"PASS {checked} subgraphs: two thresholds, whole components, exact chord ranks.")
    print("3x3 grid:", relation_counts(grid), "relations; rank", exact_rank(data.values()))


def diagnose(raw):
    arms = [tuple(map(Fraction, token.split(','))) for token in raw]
    edges, low, high, fixed = travel_graph(arms)
    print(f"Open stroke: {low} < x < {high}")
    for label, indexed in [('one sign choice', list(enumerate(edges))),
                           ('whole component', fixed)]:
        if not low and label == 'whole component':
            print('Whole component not analyzed: hubs may coincide.')
            continue
        graph = [edge for _, edge in indexed]
        cycle = shortest_cycle(graph)
        print(label, 'shortest cycle (arm numbers):', [indexed[i][0]+1 for i in cycle or []],
              'first degrees (height, squared distance):', degrees(graph))
        extras = [indexed[i][0]+1 for i in nonforest_edges(graph)]
        print('  all degrees: test', 2**len(extras), 'combinations by varying arms', extras)
    if len(edges) == len(set(edges)) and all(a >= b for a, b in arms):
        print('All elbows on one side: (equalities, three-term relations) =', relation_counts(edges))


if __name__ == '__main__':
    if len(sys.argv) > 1:
        diagnose(sys.argv[1:])
    else:
        verify()
