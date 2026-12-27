"""Independent tests of fast_parity.fast_hole, Python 3.11+, no packages.

For the exhaustive cases M=0 is certified by an explicit free partition of
twice each base table. Exact recursive subtraction tests the original table.
The reference search has no shortest-path or support-shape assumptions.
"""
from functools import lru_cache
from itertools import combinations_with_replacement, permutations
from random import Random

from fast_parity import fast_hole


def check(condition, context):
    if not condition:
        raise AssertionError(context)


def edges(c):
    return zip(c, c[1:] + c[:1])


def bases(n):
    if n == 4:
        pairs = [(3, a) for a in range(3)]
        yield [(0, 1, 2), *pairs], [
            *pairs, (3, 0, 1, 2), (3, 1, 2, 0), (3, 2, 0, 1)]
    else:
        x, y = n - 2, n - 1
        path = tuple(range(n - 2))
        for w in path[1:-1]:
            reduced = tuple(a for a in path if a != w)
            yield [(x, *path), (y, *reduced), (x, y)], [
                (x, y, *path), (y, x, *path), (x, *reduced),
                (y, *reduced), (x, y)]


def check_marks(q, result, routes):
    omissions, marked = result
    n = len(q)
    check(all(q[a][b] for a, b in marked), ("absent arc", q, result))
    check(sum(q[a][b] for a, b in marked) % 2 == 1, ("even table", q, result))
    expected = set()
    for cycle in routes:
        charged = len(cycle) == n - 1
        check(sum(e in marked for e in edges(cycle)) % 2 == charged,
              ("wrong cycle parity", q, cycle, result))
        if charged:
            expected.update(set(range(n)).difference(cycle))
    check(omissions == expected, ("omissions", q, expected, result))


def exhaust(n, limit):
    # Four bits for each count. Store supported arcs in the low bit of each
    # digit. No addition/subtraction used below can overflow a digit.
    check(0 <= limit <= 10, "arc count bound")
    bits = [[1 << (4 * (i * n + j)) for j in range(n)] for i in range(n)]
    universe = sum(map(sum, bits))

    def encode(c):
        return sum(bits[i][j] for i, j in edges(c))

    def support(state):
        return (state | state >> 1 | state >> 2 | state >> 3) & universe

    routes = [(encode(c), c) for size in range(2, n + 1)
              for c in permutations(range(n), size) if min(c) == c[0]]
    free = [mask for mask, c in routes if len(c) != n - 1]
    by_arc = {bit: [mask for mask in free if mask & bit]
              for row in bits for bit in row}

    @lru_cache(maxsize=120000)
    def can_clear(state):
        if not state:
            return True
        available = support(state)
        pivot = available & -available
        return any(c & available == c and can_clear(state - c)
                   for c in by_arc[pivot])

    def decode(state):
        return [[state >> (4 * (i * n + j)) & 15 for j in range(n)]
                for i in range(n)]

    if n <= 5:
        # All balanced 0/1 graphs, independently of the core description:
        # each is an arc-disjoint union of simple cycles. Exclude a graph as
        # M>0 only after verifying a positive unary or pair score as well.
        graphs = {0}
        for mask, _ in routes:
            graphs.update([x | mask for x in graphs if not x & mask])
        zero = holes = 0
        for state in graphs:
            q = decode(state)
            if not can_clear(2 * state):
                for *v, k in permutations(range(n)):
                    score = q[v[-1]][v[0]] - sum(q[k][j] for j in v[1:])
                    score -= sum(q[i][j] for a, i in enumerate(v) for j in v[a+2:])
                    if max(score, score + q[v[-2]][k] - q[k][v[-1]]) > 0:
                        break
                else:
                    raise AssertionError(("M not certified", q))
                continue
            zero += 1
            result = fast_hole(q)
            check((result is None) == can_clear(state), ("binary verdict", q, result))
            if result is not None:
                holes += 1
                check_marks(q, result, (c for m, c in routes if m & state == m))
        print(f"n={n}: all {len(graphs)} balanced binary tables, "
              f"{zero} with M=0, {holes} holes: OK.")

    seen = set()
    blocked = 0
    for base, doubled in bases(n):
        initial = sum(map(encode, base))
        check(all(len(c) != n - 1 and len(c) == len(set(c)) for c in doubled)
              and 2 * initial == sum(map(encode, doubled)), ("2q", base))
        for size in range(limit + 1):
            for extra in combinations_with_replacement(free, size):
                state = initial + sum(extra)
                if state in seen:
                    continue
                seen.add(state)
                q = decode(state)
                result = fast_hole(q)
                check((result is None) == can_clear(state), ("verdict", q, result))
                if result is not None:
                    blocked += 1
                    available = support(state)
                    check_marks(q, result, (c for mask, c in routes
                                            if mask & available == mask))
    print(f"n={n}, extra free cycles <= {limit}: {len(seen)} distinct tables, "
          f"{blocked} holes; exact partitions, omissions and marks OK.")
    can_clear.cache_clear()
    return len(seen), blocked


def relabeled_cases():
    """Boundary jumps, a reversed adjacent pair, ties in the shortest path.

    Include very large integral counts. Each case consists of one base and
    free cycles. A returned separator is checked against every supported cycle
    by independent DFS. Doubling a case gives a known free table.
    """
    rng = Random(19613)
    count = 0
    for n in (5, 6, 7, 9, 16, 40, 80):
        path = tuple(range(n - 2))
        x, y = n - 2, n - 1
        for w in sorted({1, (n - 2) // 2, n - 4}):
            for v in (w - 1, w + 1):
                for branch in (x, y):
                    labels = list(range(n))
                    rng.shuffle(labels)
                    q = [[0] * n for _ in range(n)]
                    base = [(x, *path), (y, *(i for i in path if i != w)), (x, y)]
                    extra = [(branch, *(i for i in path if i != v)),
                             (v, w), (x, y, *path), (y, x, *path)]
                    for cycle in base + extra:
                        weight = 1 if cycle in base else (1 << 170) + rng.randrange(19)
                        for a, b in edges(cycle):
                            q[labels[a]][labels[b]] += weight
                    adj = [[j for j, value in enumerate(row) if value] for row in q]

                    def visit(route):
                        for j in adj[route[-1]]:
                            if j == route[0]:
                                yield route
                            elif j > route[0] and j not in route:
                                yield from visit(route + (j,))

                    result = fast_hole(q)
                    check(result is not None, ("missed relabeled hole", n, w, v))
                    check_marks(q, result, (c for i in range(n) for c in visit((i,))))
                    check(result[0] == {labels[i] for i in (x, y, v, w)},
                          ("wrong boundary omissions", n, w, v))
                    check(fast_hole([[2 * z for z in row] for row in q]) is None,
                          ("doubled", n, w, v))
                    count += 1
    print(f"{count} relabeled holes through n=80, plus their doubles: OK.")


def main():
    relabeled_cases()
    total = blocked = 0
    for n, limit in [(4, 4), (5, 3), (6, 2), (7, 1)]:
        cases, holes = exhaust(n, limit)
        total += cases
        blocked += holes
    print(f"{total} distinct exhaustive tables; {blocked} holes.")


if __name__ == "__main__":
    main()
