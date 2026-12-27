"""Shared simple-cycle budgets (budgets.md), Python 3.11+, standard library.

Input q is a balanced marginal flow, not the original norm coefficients.
Numbers are integers or quoted rational strings. Output is JSON. Vertices
are numbered from 1. A cycle's last vertex leads back to its first.
The default bounds take O(n^3) arithmetic operations and O(n^2) space.
An exponential subset DP is retained only for comparison (bounds_dp).
--witness builds a dense LP on all simple cycles; use it for small n.
"""
import argparse
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations
import json
from math import lcm
from pathlib import Path
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rational(x):
    require(type(x) in (int, str, Q), "use exact integers or quoted fractions")
    return Q(x)


def parse(rows):
    require(type(rows) is list and len(rows) >= 4, "expected at least 4 rows")
    n = len(rows)
    require(all(type(r) is list and len(r) == n for r in rows), "not a square matrix")
    q = [list(map(rational, r)) for r in rows]
    for i, row in enumerate(q):
        require(row[i] == 0 and min(row) >= 0, "expected nonnegative flow and zero diagonal")
        require(sum(row) == sum(r[i] for r in q), f"flow imbalance at {i + 1}")
    return q


def example():
    q = [[Q(i != j, 10) for j in range(5)] for i in range(5)]
    for route in [(0, 1, 2, 3, 0), (0, 2, 4, 0)]:
        for i, j in zip(route, route[1:]):
            q[i][j] += 1
    return q


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def prefer_short(cycle, outgoing, degree):
    """If an (n-1)-cycle has an internal chord, peel its short return."""
    n = len(degree)
    outside = omitted(n, cycle)
    if outside is None:
        return cycle
    for a, i in enumerate(cycle):
        successor = cycle[(a + 1) % (n - 1)]
        # At most two distinct successors are not internal chords.
        for offset in range(min(3, degree[i])):
            j = outgoing[i][degree[i] - 1 - offset]
            if j != successor and j != outside:
                b = cycle.index(j)  # at most one linear search per call
                # Walk j -> ... -> i forward, then close with chord i -> j.
                return cycle[b:a+1] if b < a else cycle[b:] + cycle[:a+1]
    return cycle


def decompose(q):
    """O(n^3) peeling; at most 3(n-1) cycles ever need scores.

    The first (n-1)-cycle actually removed is chordless. At that time,
    all remaining arcs lie on it or touch its omitted vertex, so at most
    3(n-1) arcs remain. Each removal permanently deletes at least one arc.
    """
    n = len(q)
    residual = [list(row) for row in q]
    # Fixed-capacity active prefixes and inverse indices avoid resizing,
    # hashing and linear deletions, even when peeling a non-tail chord.
    outgoing = [[0] * n for _ in range(n)]
    position = [[-1] * n for _ in range(n)]
    degree = [0] * n
    for i, row in enumerate(q):
        for j in reversed(range(n)):
            if row[j]:
                position[i][j] = degree[i]
                outgoing[i][degree[i]] = j
                degree[i] += 1
    for start in range(n):
        while degree[start]:
            vertex = start
            index = [-1] * n
            walk = [0] * n
            length = 0
            # Balance ensures every reached vertex has a successor.
            while index[vertex] < 0:
                index[vertex] = length
                walk[length] = vertex
                length += 1
                vertex = outgoing[vertex][degree[vertex] - 1]
            cycle = prefer_short(tuple(walk[index[vertex]:length]), outgoing, degree)
            weight = min(residual[i][j] for i, j in arcs(cycle))
            for i, j in arcs(cycle):
                residual[i][j] -= weight
                if not residual[i][j]:
                    slot = position[i][j]
                    degree[i] -= 1
                    tail = outgoing[i][degree[i]]
                    outgoing[i][slot] = tail
                    position[i][tail] = slot
                    position[i][j] = -1
            yield cycle, weight


def bounds(table):
    """All positive scores hit an (n-1)-cycle of any one decomposition.

    For a positive J the cycle may be either branch; swap the branch
    labels using symmetry. Score each resulting order on the ORIGINAL
    flow. One initial O(n^2) score and O(n) rotation updates per cycle.
    """
    n = len(table)
    scale = lcm(*(x.denominator for row in table for x in row))
    q = [[int(scale * x) for x in row] for row in table]
    U = [0] * n
    P = [[0] * n for _ in range(n)]
    for v, _ in decompose(q):
        k = omitted(n, v)
        if k is None:
            continue
        L = q[v[-1]][v[0]] - sum(q[k][j] for j in v[1:])
        L -= sum(q[i][j] for a, i in enumerate(v) for j in v[a+2:])
        for r, first in enumerate(v):
            last = v[r - 1]
            J = L + q[v[r - 2]][k] - q[k][last]
            U[k] = max(U[k], L)
            P[last][k] = P[k][last] = max(P[k][last], J)
            L += q[k][v[(r + 1) % len(v)]] - q[first][k]
    return [Q(x, scale) for x in U], [[Q(x, scale) for x in row] for row in P]


def bounds_dp(table):
    """Compute all the unary and pair bounds; clear denominators once."""
    n = len(table)
    scale = lcm(*(x.denominator for row in table for x in row))
    q = [[int(scale * x) for x in row] for row in table]
    U = [0] * n
    P = [[0] * n for _ in range(n)]
    full = (1 << n) - 1
    outgoing = list(map(sum, q))
    incoming = [[0] * (1 << n) for _ in range(n)]
    for j in range(n):
        for mask in range(1, full + 1):
            bit = mask & -mask
            incoming[j][mask] = incoming[j][mask ^ bit] + q[bit.bit_length() - 1][j]

    for a in range(n):
        @lru_cache(None)
        def skips(mask, b):
            # Minimum forward-skip penalty over orders from a to b on mask.
            # Appending b charges all prior entries except its predecessor.
            prev = mask ^ (1 << b)
            if prev == 1 << a:
                return 0
            return incoming[b][prev] + min(skips(prev, i) - q[i][b]
                                           for i in bits(prev ^ (1 << a)))

        others = full ^ (1 << a)
        for k in bits(others):
            mask = full ^ (1 << k)
            for b in bits(mask ^ (1 << a)):
                value = q[b][a] - skips(mask, b) - outgoing[k] + q[k][a]
                U[k] = max(U[k], value)
        # Formula (2) uses the same DP, on the common n-2 vertices.
        for k, j in combinations(bits(others), 2):
            mask = full ^ (1 << k) ^ (1 << j)
            base = q[k][a] + q[j][a] - q[k][j] - q[j][k]
            for b in bits(mask ^ (1 << a)):
                early = mask ^ (1 << b)
                value = base - skips(mask, b) - incoming[k][early] - incoming[j][early]
                P[j][k] = P[k][j] = max(P[k][j], value)
        skips.cache_clear()
    return [Q(x, scale) for x in U], [[Q(x, scale) for x in row] for row in P]


def report(table, budget=None):
    q = parse(table)
    n = len(q)
    U, P = bounds(q)
    M = max(max(U), max(map(max, P)))
    F = max(max(U), M / 2)
    if budget is None:
        t = [Q(0)] * n
    elif budget == "minima":
        t = U
    elif budget == "fair":
        t = [F] * n
    else:
        require(isinstance(budget, (list, tuple)) and len(budget) == n,
                f"expected {n} budget values")
        t = list(map(rational, budget))
        require(min(t) >= 0, "negative budget")
    D = max(Q(0), max(x - y for x, y in zip(U, t)),
            max(P[i][j] - t[i] - t[j] for i, j in combinations(range(n), 2)))
    return {"table": q, "U": U, "P": P, "M": M, "F": F, "budget": t,
            "D": D, "feasible": D == 0}


def cycles(n):
    for size in range(2, n + 1):
        for subset in combinations(range(n), size):
            for suffix in permutations(subset[1:]):
                yield (subset[0],) + suffix


def arcs(cycle):
    return zip(cycle, cycle[1:] + cycle[:1])


def omitted(n, cycle):
    return n * (n - 1) // 2 - sum(cycle) if len(cycle) == n - 1 else None


def witness(q, t):
    """Minimize sum(overflows) with X_i + slack_i - overflow_i = t_i."""
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "recursive-transfer"))
    try:
        from flow5 import optimize
    finally:
        sys.path.pop(0)
    n = len(q)
    edges = list(permutations(range(n), 2))
    rows = {edge: i for i, edge in enumerate(edges)}
    routes = list(cycles(n))
    e, r = len(edges), len(routes)
    A = [[0] * (r + 2 * n) for _ in range(e + n)]
    for j, route in enumerate(routes):
        for edge in arcs(route):
            A[rows[edge]][j] = 1
        k = omitted(n, route)
        if k is not None:
            A[e + k][j] = 1
    for i in range(n):
        A[e + i][r + i] = 1
        A[e + i][r + n + i] = -1
    rhs = [q[i][j] for i, j in edges] + t
    scale = lcm(*(x.denominator for x in rhs))
    x, y, _ = optimize(A, [int(v * scale) for v in rhs], [0] * (r + n) + [1] * n)
    costs = [Q(0)] * n
    used = []
    for j, amount in sorted(x.items()):
        if j >= r:
            continue
        route = routes[j]
        used.append({"cycle": [i + 1 for i in route], "weight": amount / scale})
        k = omitted(n, route)
        if k is not None:
            costs[k] += amount / scale
    prices = [[Q(0)] * n for _ in range(n)]
    for i, j in edges:
        prices[i][j] = y[rows[i, j]]
    return {"cycles": used, "X": costs, "y": prices, "c": [-v for v in y[e:]]}


def verify(obj):
    """Rebuild metadata, then check primal and dual without the LP solver."""
    expected = report(obj["table"], obj["budget"])
    for field, value in expected.items():
        require(json.dumps(obj[field], default=str) == json.dumps(value, default=str),
                f"inconsistent report: {field}")
    q, t, D = expected["table"], expected["budget"], expected["D"]
    n = len(q)
    cert = obj["witness"]
    recovered = [[Q(0)] * n for _ in range(n)]
    costs = [Q(0)] * n
    for record in cert["cycles"]:
        w, route = rational(record["weight"]), record["cycle"]
        require(w > 0 and type(route) is list and 2 <= len(route) <= n, "bad cycle")
        require(all(type(i) is int and 1 <= i <= n for i in route)
                and len(set(route)) == len(route), "not a simple cycle")
        for i, j in arcs(route):
            recovered[i - 1][j - 1] += w
        if len(route) == n - 1:
            k, = set(range(1, n + 1)) - set(route)
            costs[k - 1] += w
    require(recovered == q, "edges not recovered")
    require(costs == list(map(rational, cert["X"])), "incorrect X")
    require(sum(max(x - b, 0) for x, b in zip(costs, t)) == D, "primal cost mismatch")

    c = list(map(rational, cert["c"]))
    y = [list(map(rational, row)) for row in cert["y"]]
    require(len(c) == n and min(c) >= 0 and max(c) <= 1, "invalid dual cap prices")
    require(len(y) == n and all(len(row) == n and row[i] == 0
                                for i, row in enumerate(y)), "invalid price matrix")
    for route in cycles(n):
        score = sum(y[i][j] for i, j in arcs(route))
        cap = 0
        if len(route) == n - 1:
            k, = set(range(n)) - set(route)
            cap = c[k]
        require(score <= cap, "dual cycle constraint violated")
    dual = sum(y[i][j] * q[i][j] for i, j in permutations(range(n), 2))
    require(dual - sum(a * b for a, b in zip(c, t)) == D, "dual cost mismatch")
    return D


def solve(table, budget=None, with_witness=False):
    obj = report(table, budget)
    if with_witness:
        obj["witness"] = witness(obj["table"], obj["budget"])
        verify(obj)
    return obj


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--table", type=Path, help="square JSON array; default: five-point conflict")
    group = cli.add_mutually_exclusive_group()
    group.add_argument("--budget", nargs="+", help="n values, separated by spaces or commas (default: zeros)")
    group.add_argument("--fair", action="store_const", const="fair", dest="budget", help="set every budget to F")
    group.add_argument("--minima", action="store_const", const="minima", dest="budget", help="set budgets to U")
    cli.add_argument("--witness", action="store_true", help="include checked primal/dual certificate")
    cli.add_argument("--verify", type=Path, help="check saved --witness JSON without running simplex")
    args = cli.parse_args()
    try:
        if args.verify is not None:
            if args.table is not None or args.budget is not None or args.witness:
                cli.error("use --verify alone")
            D = verify(json.loads(args.verify.read_text("utf-8-sig")))
            print("Exact primal and dual verified. D =", D)
            return
        rows = json.loads(args.table.read_text("utf-8-sig")) if args.table else example()
        budget = args.budget
        if isinstance(budget, list):
            budget = [item for token in budget for item in token.split(",") if item]
        result = solve(rows, budget, args.witness)
        print(json.dumps(result, default=str, indent=2))
    except (OSError, ValueError, KeyError, TypeError, ZeroDivisionError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
