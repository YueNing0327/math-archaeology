"""Exact finite cross-checks for holes.md (Python 3.11+, no packages).

1. For every relative position of the omitted and exchanged vertices, test
   the doubled identities edge by edge and solve the integral minimum afresh.
2. Exhaust fixed H plus a bounded multiset of arbitrary free cycles. Every
   outcome has a certificate: a positive score, a free decomposition, or an
   exhaustive failed free search together with a core and a free remainder.
"""
from functools import lru_cache
from itertools import combinations_with_replacement, permutations

from verify_examples import check, flow, minimum


def cores(n):
    m = n - 1
    h = tuple(range(1, n))
    if n == 4:
        pairs = [(i, n) for i in h]
        doubled = [h[:j] + (n,) + h[j:] for j in range(m)] + pairs
        yield [h] + pairs, doubled
        return
    # Fix x=1 by cyclic symmetry; w may be any nonadjacent vertex.
    for w in range(3, m):
        short = tuple(i for i in h if i != w)
        swapped = (n,) + short[1:]
        full = [(n,) + h, (1, n) + h[1:]]
        yield [h, swapped, (1, n)], full + [short, swapped, (1, n)]


def verify_identities():
    positions = exchanges = 0
    for n in range(4, 21):
        m = n - 1
        for original, doubled in cores(n):
            q = flow(original)
            check(q + q == flow(doubled), ("core edges", original))
            check(all(len(c) != m for c in doubled), ("core price", doubled))
            values = [minimum(n, flow(original*t)) for t in range(1, 5)]
            check(values == [1, 0, 1, 0], ("core multiples", original, values))
            positions += 1
        if n == 4:
            continue
        h = tuple(range(1, m+1))
        cx = (1, n, *range(3, m))
        cy = (*range(4, m+1), n, 2)
        replacement = [(1, n, *range(2, m+1))]
        if m == 4:
            replacement.append((1, 2, 4, n, 3))
        else:
            replacement += [(1, 2, *range(4, m)), (*range(3, m+1), n)]
        check(flow([h, cx, cy]) == flow(replacement), ("adjacent edges", n))
        check(all(len(c) != m for c in replacement), ("adjacent price", n))
        exchanges += 1
    print(f"n=4..20: {positions} core positions, multiples 1..4;"
          f" {exchanges} adjacent exchanges checked edge by edge.")


def rotations(q, h, k):
    """The single and double scores with H as first positive ring."""
    for i in range(len(h)):
        v = h[i:] + h[:i]
        single = q[v[-1], v[0]]
        single -= sum(q[x, y] for a, x in enumerate(v) for y in v[a+2:])
        single -= sum(q[k, y] for y in v[1:])
        yield single
        yield single + q[v[-2], k] - q[k, v[-1]]


def exhaust(n, limit):
    h = tuple(range(1, n))
    vertices = h + (n,)
    # Base 16 edge multiplicities. Each field stays below 8, so its high
    # bit can check a subtraction without borrowing across field boundaries.
    edge = {e: 1 << (4*j) for j, e in enumerate(permutations(vertices, 2))}
    guard = 8*sum(edge.values())
    check(limit+1 < 8, "field overflow")

    def encode(q):
        return sum(edge[e]*count for e, count in q.items())

    def contains(q, sub):
        return ((q | guard) - sub) & guard == guard

    free = []
    by_edge = {e: [] for e in edge.values()}
    for length in range(2, n+1):
        if length == n-1:
            continue
        for c in permutations(vertices, length):
            if min(c) != c[0]:
                continue
            q = flow([c])
            code = encode(q)
            losses = list(rotations(q, h, n))
            check(max(losses) <= 0, ("invalid lower bound", n, c))
            # A score on H starts at one. A negative score on a free
            # summand disqualifies that bound from witnessing positivity.
            mask = sum(1 << i for i, value in enumerate(losses) if value < 0)
            free.append((code, mask))
            for e in q:
                by_edge[edge[e]].append(code)

    @lru_cache(maxsize=None)
    def clears(q):
        if not q:
            return True
        pivot = q & -q
        # The least nonzero field need not have its least bit set.
        pivot = 1 << (((pivot.bit_length()-1)//4)*4)
        return any(clears(q-c) for c in by_edge[pivot] if contains(q, c))

    candidates = set()
    for original, _ in cores(n):
        q = flow(original)
        for p in permutations(vertices):
            candidates.add(sum(edge[p[i-1], p[j-1]]*v for (i, j), v in q.items()))
    charged = encode(flow([h]))
    check(set(rotations(flow([h]), h, n)) == {1}, ("H scores", n))
    all_lost = (1 << (2*len(h))) - 1
    covered, positive, clear, holes = set(), 0, 0, 0
    for size in range(limit+1):
        for subset in combinations_with_replacement(free, size):
            graph, lost = charged, 0
            for code, mark in subset:
                graph += code
                lost |= mark
            if graph in covered:
                continue
            covered.add(graph)
            if lost != all_lost:
                positive += 1
            elif clears(graph):
                clear += 1
            else:
                check(any(contains(graph, c) and clears(graph-c) for c in candidates),
                      ("missing core", n, graph))
                holes += 1
    check(holes > 0 and len(covered) == positive + clear + holes, ("counts", n))
    print(f"n={n}, H + <= {limit} free rings: {len(covered)} distinct tables;"
          f" positive={positive}, clear={clear}, holes={holes}.")


if __name__ == "__main__":
    verify_identities()
    for n, limit in [(4, 6), (5, 4), (6, 2)]:
        exhaust(n, limit)
