"""Finite independent verification of integral.py, Python 3.11+.

For small graphs, enumerate all supported directed simple cycles. Use
least-bit elimination for the free span, and recursive edge subtraction
for integer optima. Neither check invokes a linear-program optimizer.
"""
from functools import lru_cache
from itertools import permutations, combinations_with_replacement, product
from random import Random
from common import require
from integral import example, solve, support_space


def flow(n, routes):
    q = [[0] * n for _ in range(n)]
    for route in routes:
        for i, j in zip(route, route[1:] + route[:1]):
            q[i][j] += 1
    return q


def supported(q):
    n = len(q)
    for size in range(2, n + 1):
        for route in permutations(range(n), size):
            if min(route) != route[0]:
                continue
            edges = [(i, j) for i, j in zip(route, route[1:] + route[:1])]
            if all(q[i][j] for i, j in edges):
                omitted = None
                if size == n - 1:
                    omitted, = set(range(n)).difference(route)
                yield omitted, tuple(i * n + j for i, j in edges)


def low_reduce(rows, x):
    while x and (x & -x) in rows:
        x ^= rows[x & -x]
    return x


def check_space(q, routes):
    n = len(q)
    rows, missing = {}, set()
    for k, cycle in routes:
        if k is None:
            v = low_reduce(rows, sum(1 << p for p in cycle))
            if v:
                rows[v & -v] = v
        else:
            missing.add(k)
    basis, omitted = support_space(q)
    require(missing == omitted, "wrong supported omissions")
    require(len(rows) == len(basis) and all(not low_reduce(rows, v) for v in basis.values()),
            "disagreement on supported free span")
    parity = sum((q[i][j] % 2) << (i * n + j) for i in range(n) for j in range(n))
    return missing, not low_reduce(rows, parity), parity


def attainable(q, routes):
    # Branch on one remaining edge and try every fitting simple cycle
    # through it. Compute all attainable costs, not just minimum total.
    n = len(q)
    by_edge = [[] for _ in range(n * n)]
    for k, route in routes:
        for p in route:
            by_edge[p].append((k, route))

    @lru_cache(None)
    def visit(state):
        if not any(state):
            return {(0,) * n}
        pivot = min((p for p, v in enumerate(state) if v), key=lambda p: len(by_edge[p]))
        values = set()
        for k, route in by_edge[pivot]:
            if all(state[p] for p in route):
                rest = list(state)
                for p in route:
                    rest[p] -= 1
                children = visit(tuple(rest))
                if k is None:
                    values.update(children)
                else:
                    for child in children:
                        values.add(child[:k] + (child[k] + 1,) + child[k+1:])
        require(values, "unbalanced residual")
        return values

    result = visit(tuple(x for row in q for x in row))
    visit.cache_clear()
    return result


def check(q, budgets):
    n = len(q)
    routes = list(supported(q))
    missing, member, parity = check_space(q, routes)
    values = attainable(q, routes)
    minimum = min(map(sum, values))
    fair = min(map(max, values))
    for t in budgets:
        obj = solve(q, t)
        fast = solve(q, t, fast=True)
        require(all(fast[k] == obj[k] for k in obj if k != "support"),
                ("fast/DP mismatch", q, t))
        D = min(sum(max(0, x - y) for x, y in zip(cost, t)) for cost in values)
        require((obj["I"], obj["F_Z"], obj["D_Z"]) == (minimum, fair, D),
                ("integer optimum mismatch", q, t, values, obj))
        if obj["M"] == 0:
            support = obj["support"]
            require(support["in_free_span"] == member, "parity mismatch")
            require(set(support["omitted"]) == {i + 1 for i in missing}, "omissions")
            if not member:
                require(fast["support"]["omitted"] == support["omitted"], "fast omissions")
                z = sum(1 << ((i - 1) * n + j - 1) for i, j in support["separator"])
                require((parity & z).bit_count() % 2 == 1, "invalid separator on q")
                require(all(sum((z >> p) & 1 for p in c) % 2 == 0
                            for k, c in routes if k is None), "odd free cycle")
                require({x.index(1) for x in values if sum(x) == 1} == missing,
                        "charged omission not realized at minimum")
    return int(obj["M"] == 0 and minimum == 1)


def core(n):
    h = tuple(range(n - 1))
    if n == 4:
        return [h, (0, 3), (1, 3), (2, 3)]
    return [h, (n - 1, 1, *range(3, n - 1)), (0, n - 1)]


def main():
    rng = Random(370423)
    check(example(), list(product(range(2), repeat=5)))
    require(solve(example())["support"]["omitted"] == [2, 4, 5], "wrong core omissions")
    print("Five-point core: 32 binary budgets OK; omissions 2,4,5.")
    count = holes = 0
    small = [c for size in (2, 3, 4) for c in permutations(range(4), size)
             if min(c) == c[0]]
    for length in range(4):
        for routes in combinations_with_replacement(small, length):
            holes += check(flow(4, routes), [[rng.randrange(2) for _ in range(4)]])
            count += 1
    print(f"n=4: {count} cycle multisets, {holes} integer gaps (with repetitions).")
    total = gaps = 0
    for n in range(4, 9):
        for factor in range(1, 4):
            q = flow(n, factor * core(n))
            require(check(q, [[0] * n, [1] * n]) == factor % 2, "core multiplicity")
        dense = [[int(i != j) for j in range(n)] for i in range(n)]
        check_space(dense, list(supported(dense)))
    print("n=4..8: dense support spaces and core multiples 1..3 OK.")
    for n, trials in [(5, 120), (6, 60), (7, 12)]:
        for trial in range(trials):
            routes = core(n) if trial % 2 else [tuple(range(n - 1))]
            for _ in range(rng.randrange(1, 4)):
                routes.append(tuple(rng.sample(range(n), rng.randrange(2, n + 1))))
            q = flow(n, routes)
            t = [rng.randrange(3) for _ in range(n)]
            gaps += check(q, [t])
            total += 1
    print(f"n=5..7: {total} seeded tables, {gaps} integer gaps; exact checks OK.")
    for n in (50, 64):
        for factor in (1, 2):
            q = flow(n, core(n) * factor)
            result = solve(q, fast=True)
            require(result["M"] == 0 and result["I"] == factor % 2
                    and result["D_Z"] == factor % 2, "large core multiplicity")
            if factor == 1:
                require(result["support"]["omitted"] == [1, 3, n], "large core omissions")
    print("Fast vs DP on all preceding budgets; n=50,64 core and double via fast OK.")
    for q, t in [(example(), [0, 0, 0, 0, "1/2"]),
                 ([["0" if i == j else "1/2" for i in range(4)] for j in range(4)], None)]:
        try:
            solve(q, t)
        except ValueError:
            continue
        raise AssertionError("noninteger accepted")
    print("Nonintegral inputs rejected; integral.py OK.")


if __name__ == "__main__":
    main()
