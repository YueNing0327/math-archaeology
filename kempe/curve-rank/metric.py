"""Check the finite-metric and prescribed-turn constructions in metric.md.

Run from the repository root: python -B kempe/curve-rank/metric.py
Exact finite checks, not a numerical search for Brouwer fixed points.
"""
import argparse
from collections import deque
from fractions import Fraction as Q
from itertools import combinations
import json
from math import ceil, inf
from pathlib import Path

if __package__:
    from .ports import Ports
    from .port_graph import distances, line_graph, verify_stations
else:
    from ports import Ports
    from port_graph import distances, line_graph, verify_stations


def graph_metric(graph):
    return [distances(graph, {i: 0}) for i in range(len(graph))]


def check_table(table):
    n = len(table)
    if n < 2 or any(len(row) != n for row in table):
        raise ValueError("Expected a square table with at least two points.")
    for i in range(n):
        if table[i][i] != 0:
            raise ValueError("The diagonal must be zero.")
        for j in range(i):
            length = table[i][j]
            if not 0 < length < inf or length != table[j][i]:
                raise ValueError("Expected finite symmetric positive distances.")
            if any(length > table[i][k]+table[k][j] for k in range(n)):
                raise ValueError("Triangle inequality violated.")


def atomic_edges(table):
    check_table(table)
    n = len(table)
    return [(i, j) for i, j in combinations(range(n), 2)
            if all(table[i][j] < table[i][k]+table[k][j]
                   for k in range(n) if k not in (i, j))]


def turn_colors(table, edges):
    """Local incidences are independent: (i,j) and (j,i) need not agree."""
    colors = {}
    for center in range(len(table)):
        ends = [i+j-center for i, j in edges if center in (i, j)]
        for seed in ends:
            if (center, seed) in colors:
                continue
            colors[center, seed] = 0
            queue = deque([seed])
            while queue:
                x = queue.popleft()
                for y in ends:
                    if table[x][y] != table[x][center]+table[center][y]:
                        continue
                    opposite = 1-colors[center, x]
                    if (center, y) not in colors:
                        colors[center, y] = opposite
                        queue.append(y)
                    elif colors[center, y] != opposite:
                        return None
    return colors


def build_network(table, edges, colors=None):
    """Terminals have indices 0..n-1. Every corridor gets private interior hubs."""
    n = len(table)
    counts = [n, n]
    ports = [(i, i, Q(0)) for i in range(n)]
    for i, j in edges:
        height = Q(table[i][j])/2
        start = 0 if colors is None else colors[i, j]
        finish = 0 if colors is None else colors[j, i]
        levels = [0, height, height, 0] if start == finish else [0, height, 0]
        side, u = start, i
        for step, level in enumerate(levels):
            if step == len(levels)-1:
                v = j
                assert 1-side == finish
            else:
                v = counts[1-side]
                counts[1-side] += 1
            ports.append((v, u, level) if side else (u, v, level))
            u, side = v, 1-side
        # Continue with a fresh channel, keeping only terminal vertices.
    return Ports(*counts, ports, max(1, max(map(max, table))))


def without(graph, vertex):
    return [{v: w for v, w in row.items() if v != vertex} if i != vertex else {}
            for i, row in enumerate(graph)]


def check_network(table, edges, colors, factors=False):
    n = len(table)
    model = build_network(table, edges, colors)
    graph = line_graph(model.edges)
    if factors:
        verify_stations(model)
    for i in range(n):
        assert distances(graph, {i: 0})[:n] == table[i]
    if colors is not None:
        # If all shortest paths need a turn at j, the station A_j itself
        # must be indispensable, not merely some port incident to its hub.
        original = [{} for _ in range(n)]
        for i, j in edges:
            original[i][j] = original[j][i] = table[i][j]
        for j in range(n):
            cut_graph, cut_original = without(graph, j), without(original, j)
            for i in range(n):
                if i == j:
                    continue
                projected = distances(cut_graph, {i: 0})
                true = distances(cut_original, {i: 0})
                for k in range(n):
                    if k != j:
                        assert (projected[k] > table[i][k]) == (true[k] > table[i][k])
    return model


def named_examples():
    examples = {
        "strict metric": [[0, 3, 5], [3, 0, 4], [5, 4, 0]],
        "path": [[abs(i-j) for i in range(5)] for j in range(5)],
        "square": [[min(abs(i-j), 4-abs(i-j)) for i in range(4)] for j in range(4)],
        "three-leaf star": [[0, 1, 1, 1], [1, 0, 2, 2], [1, 2, 0, 2], [1, 2, 2, 0]],
        "odd turns": [[0]+[1]*5]+[
            [1]+[0 if i == j else (2 if (i-j) % 5 in (1, 4) else Q(3, 2))
                 for j in range(5)] for i in range(5)],
    }
    for name, table in examples.items():
        edges = atomic_edges(table)
        colors = turn_colors(table, edges)
        assert (colors is None) == (name in {"three-leaf star", "odd turns"})
        model = check_network(table, edges, colors, factors=True)
        print(f"{name}: {len(edges)} essential pairs, {model.m} ports, "
              f"degree {2*model.d}; " + ("approximation only" if colors is None
                                         else "exact criterion passed"))
        if name == "three-leaf star":
            graph = without(line_graph(model.edges), 0)
            assert distances(graph, {1: 0})[2] == 2


def unweighted_examples():
    for n in range(2, 6):
        possible = list(combinations(range(n), 2))
        total = exact = 0
        for bits in range(1 << len(possible)):
            edges = [pair for i, pair in enumerate(possible) if (bits >> i) & 1]
            graph = [{} for _ in range(n)]
            for i, j in edges:
                graph[i][j] = graph[j][i] = 1
            table = graph_metric(graph)
            if inf in table[0]:
                continue
            assert atomic_edges(table) == edges
            total += 1
            colors = turn_colors(table, edges)
            assert equality_test(table)["exact"] == (colors is not None)
            check_network(table, edges, colors)
            exact += colors is not None
        print(f"n={n}: {total} connected labeled graphs; {exact} pass the turn test.")


def equality_test(table):
    """Exact classification using *all* points at each center.

    Return a verifiable matrix of signs, or a center and one odd cycle.
    Point indices in this certificate are zero-based.
    """
    check_table(table)
    n = len(table)
    colors = [[None]*n for _ in range(n)]
    for center, row in enumerate(colors):
        parent = [None]*n
        for root in range(n):
            if root == center or row[root] is not None:
                continue
            row[root] = 0
            queue = deque([root])
            while queue:
                x = queue.popleft()
                for y in range(n):
                    if y == center or table[x][y] != table[x][center]+table[center][y]:
                        continue
                    if row[y] is None:
                        row[y] = 1-row[x]
                        parent[y] = x
                        queue.append(y)
                    elif row[y] == row[x]:
                        def ancestors(z):
                            path = []
                            while z is not None:
                                path.append(z)
                                z = parent[z]
                            return path
                        a, b = ancestors(x), ancestors(y)
                        while a and b and a[-1] == b[-1]:
                            joint = a.pop()
                            b.pop()
                        cycle = a+[joint]+b[::-1]
                        assert len(cycle) >= 3 and len(cycle) % 2 == 1
                        assert len(set(cycle)) == len(cycle)
                        assert all(table[i][k] == table[i][center]+table[k][center]
                                   for i, k in zip(cycle, cycle[1:]+cycle[:1]))
                        return {"exact": False, "center": center, "odd_cycle": cycle}
    return {"exact": True, "local_colors": colors}


def approximate(table, tolerance):
    """Emit a rational approximation, not the nonconstructive fixed point."""
    if tolerance <= 0:
        raise ValueError("Tolerance must be positive.")
    edges = atomic_edges(table)
    n = len(table)
    scale = min(table[i][j] for i, j in edges)
    model = build_network(table, edges)
    H = max(model.H_min, ceil((model.m-1)*model.bound/(tolerance*scale)))
    assert Q((model.m-1)*model.bound, H) <= tolerance*scale
    data = model.export(H, range(1, n+1))
    data["guarantee"] = "rho <= intrinsic distance / unit <= (1+tolerance)*rho"
    data["tolerance"] = str(tolerance)
    data["point_rule"] = "Row i (zero-based) of rho corresponds to station i+1"
    data["rho"] = [[str(x) for x in row] for row in table]
    return data


def obstruction_examples():
    count = 0
    for size in range(3, 20, 2):
        table = [[0]+[1]*size]+[
            [1]+[0 if i == j else (2 if (i-j) % size in (1, size-1) else Q(3, 2))
                 for j in range(size)] for i in range(size)]
        result = equality_test(table)
        assert not result["exact"] and len(result["odd_cycle"]) == size
        for remove in range(size+1):
            sub = [row[:remove]+row[remove+1:] for row in table[:remove]+table[remove+1:]]
            assert equality_test(sub)["exact"]
            count += 1
    print(f"Odd obstructions through 19-cycles: {count} one-point deletions verified.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path, help="JSON array of rows, fractions as strings")
    parser.add_argument("--approximate", type=Q, help="Also emit a rational model with this tolerance")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O.")
    if args.table is None:
        if args.approximate is not None:
            parser.error("--approximate needs --table")
        named_examples()
        unweighted_examples()
        obstruction_examples()
        return
    try:
        raw = json.loads(args.table.read_text("utf-8-sig"), parse_float=Q)
        if not isinstance(raw, list) or not all(isinstance(row, list) for row in raw):
            raise ValueError("Expected a JSON array of rows.")
        if any(isinstance(v, bool) for row in raw for v in row):
            raise ValueError("Boolean distances are not supported.")
        table = [[Q(x) for x in row] for row in raw]
        certificate = equality_test(table)
        if args.approximate is not None:
            certificate["approximation"] = approximate(table, args.approximate)
    except (OSError, ValueError, TypeError, ArithmeticError) as error:
        parser.error(str(error))
    print(json.dumps(certificate, indent=2))


if __name__ == "__main__":
    main()
