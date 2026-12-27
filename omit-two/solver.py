"""Exact fractional decomposition with one budget per omitted pair (n >= 5).

Input: --table n-by-n balanced flow JSON, --budget optional symmetric n-by-n
budget JSON, both nonnegative with zero diagonal. Use integers or quoted exact
fractions/decimals. Default: (1234)+(125436)+(145632), all budgets zero.
Output: a JSON certificate. Vertices in cycles run from 1 to n; the closing
edge is implicit. D is the minimum total positive excess (with zero budgets,
the minimum total weight of length n-2 cycles). Read pairs above the diagonal.
--verify FILE checks such a certificate without the simplex or peeling module.

Python 3.11+, standard library only. Restricted master LPs are solved afresh;
finite convergence does not give a polynomial bound on their number.
"""
import argparse
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
import json
from math import lcm
from pathlib import Path
import sys

from edge_pricing import find_violation


def require(test, message):
    if not test:
        raise ValueError(message)


def exact(x):
    require(type(x) in (int, str, Q), "use integers or quoted rational numbers")
    return Q(x)


def matrix(values, n, kind):
    require(type(values) is list and len(values) == n and
            all(type(r) is list and len(r) == n for r in values),
            f"{kind}: expected a {n}-by-{n} array")
    a = [list(map(exact, row)) for row in values]
    for i, row in enumerate(a):
        require(row[i] == 0, f"{kind}: diagonal must vanish")
        if kind != "y":
            require(min(row) >= 0, f"{kind}: negative entry")
        if kind == "table":
            require(sum(row) == sum(r[i] for r in a),
                    f"unbalanced at vertex {i+1}")
        if kind in ("budget", "X", "c"):
            require(all(x == a[j][i] for j, x in enumerate(row)),
                    f"{kind}: not symmetric")
        if kind == "c":
            require(max(row) <= 1, "dual cap prices must be at most 1")
    return a


def parse(table, budget):
    require(type(table) is list and len(table) >= 5, "expected n >= 5")
    n = len(table)
    return matrix(table, n, "table"), matrix(budget, n, "budget")


def zeros(n):
    return [[Q(0)] * n for _ in range(n)]


def arcs(cycle):
    return zip(cycle, cycle[1:] + cycle[:1])


def rotate(cycle):
    i = cycle.index(min(cycle))
    return cycle[i:] + cycle[:i]


def missed_pair(n, cycle):
    if len(cycle) == n - 2:
        return tuple(sorted(set(range(n)).difference(cycle)))
    return None


def example():
    q = zeros(6)
    for cycle in [(0, 1, 2, 3), (0, 1, 4, 3, 2, 5), (0, 3, 4, 5, 2, 1)]:
        for i, j in arcs(cycle):
            q[i][j] += 1
    return q


def prior(directory, name):
    path = Path(__file__).resolve().parents[1] / directory / (name + ".py")
    spec = spec_from_file_location(name, path)
    mod = module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def master(q, t, rows, routes, optimize):
    """Primal rows: edge equalities and X + slack - excess = t.

    A zero cap charges a cycle directly. Positive caps not yet reached by
    any column have dual price 0. Reverse sign on returned budget duals.
    """
    n = len(q)
    pairs = [missed_pair(n, route) for route in routes]
    active = sorted({pair for pair in pairs if pair and t[pair[0]][pair[1]]})
    e, r, b = len(rows), len(routes), len(active)
    caps = {pair: a for a, pair in enumerate(active)}
    A = [[0] * (r + 2*b) for _ in range(e+b)]
    obj = [0] * (r+b) + [1] * b
    for col, (route, pair) in enumerate(zip(routes, pairs)):
        for edge in arcs(route):
            A[rows[edge]][col] = 1
        if pair in caps:
            A[e+caps[pair]][col] = 1
        elif pair is not None:
            obj[col] = 1
    for i in range(b):
        A[e+i][r+i] = 1
        A[e+i][r+b+i] = -1
    rhs = [q[i][j] for i, j in rows] + [t[i][j] for i, j in active]
    scale = lcm(*(v.denominator for v in rhs))
    x, dual, steps = optimize(A, [int(v*scale) for v in rhs], obj)
    charges = zeros(n)
    decomposition = []
    for col, value in sorted(x.items()):
        if col < r:
            decomposition.append({"cycle": [u+1 for u in routes[col]],
                                  "weight": value/scale})
            if pairs[col]:
                i, j = pairs[col]
                charges[i][j] += value/scale
                charges[j][i] = charges[i][j]
    D = sum((obj[col]*v for col, v in x.items()), Q(0))/scale
    y, c = zeros(n), zeros(n)
    if D:
        # At most n-1 other prices occur on any cycle using an absent arc.
        penalty = -(n-1)*max(Q(0), *dual[:e]) - 1
        for i in range(n):
            for j in range(n):
                if i != j:
                    y[i][j] = dual[rows[i, j]] if (i, j) in rows else penalty
        for i, j in combinations(range(n), 2):
            price = -dual[e+caps[i, j]] if (i, j) in caps else Q(t[i][j] == 0)
            c[i][j] = c[j][i] = price
    return {"D": D, "feasible": D == 0, "X": charges,
            "cycles": decomposition, "y": y, "c": c}, steps


def solve(table, budget=None, *, stats=None):
    """Return exact Fractions in a JSON-ready dict (use json.dumps(default=str))."""
    if budget is None:
        require(type(table) is list, "expected a square table")
        budget = zeros(len(table))
    q, t = parse(table, budget)
    n = len(q)
    edges = ((i, j) for i, row in enumerate(q) for j, x in enumerate(row) if x)
    rows = {edge: k for k, edge in enumerate(edges)}
    if not rows:
        cert = {"table": q, "budget": t, "D": Q(0), "feasible": True,
                "X": zeros(n), "cycles": [], "y": zeros(n), "c": zeros(n)}
        if stats is not None:
            stats.update(initial=0, columns=0, iterations=0, pivots=0)
        verify(cert)
        return cert

    decompose = prior("simultaneous", "common").decompose
    optimize = prior("recursive-transfer", "flow5").optimize
    routes = [rotate(route) for route, _ in decompose(q)]
    seen = set(routes)
    initial = len(routes)
    iterations = pivots = 0
    while True:
        cert, steps = master(q, t, rows, routes, optimize)
        iterations += 1
        pivots += steps
        # A zero objective is certified by the zero dual at no pricing cost.
        cycle = find_violation(cert["y"], cert["c"]) if cert["D"] else None
        if cycle is None:
            cert.update(table=q, budget=t)
            verify(cert)
            if stats is not None:
                stats.update(initial=initial, columns=len(routes),
                             iterations=iterations, pivots=pivots)
            return cert
        cycle = rotate(tuple(cycle))
        require(cycle not in seen, "pricing returned an existing column")
        require(all(edge in rows for edge in arcs(cycle)), "priced an absent edge")
        seen.add(cycle)
        routes.append(cycle)


def verify(obj):
    """No LP: check edge recovery, primal objective and unrestricted dual."""
    q, t = parse(obj["table"], obj["budget"])
    n = len(q)
    X = matrix(obj["X"], n, "X")
    y = matrix(obj["y"], n, "y")
    c = matrix(obj["c"], n, "c")
    D = exact(obj["D"])
    require(obj["feasible"] is (D == 0), "inconsistent feasibility")
    require(type(obj["cycles"]) is list, "expected cycle list")
    recovered, charges = zeros(n), zeros(n)
    for term in obj["cycles"]:
        w, labels = exact(term["weight"]), term["cycle"]
        require(w > 0 and type(labels) is list and 2 <= len(labels) <= n,
                "bad weight or length")
        require(all(type(i) is int and 1 <= i <= n for i in labels)
                and len(set(labels)) == len(labels), "not a simple cycle")
        route = tuple(i-1 for i in labels)
        for i, j in arcs(route):
            recovered[i][j] += w
        if len(route) == n-2:
            i, j = set(range(n)).difference(route)
            charges[i][j] += w
            charges[j][i] += w
    require(recovered == q, "edge flows do not match")
    require(charges == X, "incorrect pair charges")
    require(sum(max(0, X[i][j]-t[i][j]) for i, j in combinations(range(n), 2)) == D,
            "primal excess does not match")
    dual = sum(y[i][j]*v for i, row in enumerate(q) for j, v in enumerate(row))
    dual -= sum(c[i][j]*t[i][j] for i, j in combinations(range(n), 2))
    require(dual == D, "dual value does not match")
    if max(map(max, y)) > 0:
        bad = find_violation(y, c)
        require(bad is None, f"violated cycle constraint (zero-based): {bad}")
    return D


def read(path):
    return json.loads(path.read_text("utf-8-sig"))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--table", type=Path, help="flow JSON (default: six-vertex example)")
    cli.add_argument("--budget", type=Path, help="symmetric budget JSON (default: zeros)")
    cli.add_argument("--verify", type=Path, help="check a saved JSON certificate")
    cli.add_argument("--stats", action="store_true", help="write LP counters to stderr")
    args = cli.parse_args()
    try:
        if args.verify is not None:
            if args.table or args.budget or args.stats:
                cli.error("use --verify by itself")
            print("Exact primal and dual verified. D =", verify(read(args.verify)))
            return
        stats = {}
        budget = read(args.budget) if args.budget else None
        require(args.budget is None or type(budget) is list,
                "expected a budget matrix")
        obj = solve(read(args.table) if args.table else example(), budget, stats=stats)
        print(json.dumps(obj, default=str, indent=2))
        if args.stats:
            print(json.dumps(stats), file=sys.stderr)
    except (OSError, KeyError, ValueError, TypeError, ZeroDivisionError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
