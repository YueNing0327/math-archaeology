"""Exact arithmetic checks for the integrality obstructions in integer.md.

The recursive minimizer enumerates simple cycles containing a selected arc,
including only those allowed by the remaining capacities. There is no LP,
real-valued optimizer, or appeal to the proposed formulas.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations


def check(test, message):
    if not test:
        raise ArithmeticError(message)


def arcs(cycle):
    return tuple(zip(cycle, cycle[1:] + cycle[:1]))


def flow(cycles):
    result = Counter()
    for c in cycles:
        check(len(c) >= 2 and len(c) == len(set(c)), ("not simple", c))
        result.update(arcs(c))
    return result


def example(n):
    """Return one integral decomposition and two times a zero-cost fractional one."""
    if n == 4:
        return ([(1, 2), (1, 3, 4), (1, 4, 2, 3)],
                [(1, 2, 3, 4), (1, 3, 4, 2), (1, 4, 2, 3), (1, 2), (1, 3), (1, 4)])
    tail = tuple(range(6, n + 1))
    return ([(1, 2, 3, 4) + tail, (1, 3, 2, 4, 5) + tail],
            [(1, 2, 3, 4, 5) + tail, (1, 3, 2, 4, 5) + tail,
             (1, 2, 4) + tail, (1, 3, 4) + tail, (2, 3)])


def minimum(n, graph):
    pairs = tuple(sorted(graph))
    edge_id = {edge: i for i, edge in enumerate(pairs)}
    cycles = [[] for _ in pairs]
    successors = {i: [] for i in range(1, n+1)}
    for i, j in pairs:
        successors[i].append(j)

    def extend(prefix):
        for j in successors[prefix[-1]]:
            if j == prefix[0]:
                indices = tuple(edge_id[e] for e in arcs(prefix))
                for k in indices:
                    cycles[k].append((int(len(prefix) == n-1), indices))
            elif j > prefix[0] and j not in prefix:
                extend(prefix + (j,))

    for i in range(1, n+1):
        extend((i,))
    for items in cycles:
        items.sort()

    @lru_cache(maxsize=None)
    def solve(state):
        if not any(state):
            return 0
        chosen = min((i for i, amount in enumerate(state) if amount),
                     key=lambda i: len(cycles[i]))
        best = sum(state)+1
        for cost, indices in cycles[chosen]:
            if not all(state[i] for i in indices):
                continue
            rest = list(state)
            for i in indices:
                rest[i] -= 1
            best = min(best, cost + solve(tuple(rest)))
            if best == 0:
                break
        check(best <= sum(state), ("unbalanced residual", state))
        return best

    return solve(tuple(graph[e] for e in pairs))


def main():
    for n in range(4, 13):
        one, two = example(n)
        check(flow(one * 2) == flow(two), ("edge mismatch", n))
        check(sum(len(c) == n-1 for c in one) == 1, ("one", n))
        check(not any(len(c) == n-1 for c in two), ("two", n))
        values = [minimum(n, flow(t*one)) for t in range(1, 9)]
        check(values == [1, 0]*4, (n, values))
        print(f"n={n}: twice-fractional identity OK; integral minima t=1..8: {values}")
    pairs = list(combinations(range(1, 5), 2))
    one,two = example(4)
    for t in (1, 2, 3):
        dense = flow(one + t*pairs)
        check(len(dense) == 12 and min(dense.values()) >= 1, "not strictly positive")
        check(flow(two + 2*t*pairs) == dense+dense, "positive identity")
        check(minimum(4, dense) == 1, ("positive optimum", t))
    print("PASS: strictly positive four-vertex inputs Q+tJ, t=1,2,3.")


if __name__ == "__main__":
    main()
