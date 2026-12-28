"""Exact checks shared by the marked-machine and finite-metric examples.

A vertex in the line graph is indexed from zero internally. In exported
port data a station is numbered from one, as in ports.py.
"""
from fractions import Fraction
from heapq import heappop, heappush
from math import inf


def line_graph(edges):
    """Connect precisely the distinct ports with a common hub."""
    hubs = {}
    for i, (x, y, _) in enumerate(edges):
        hubs.setdefault((0, x), []).append(i)
        hubs.setdefault((1, y), []).append(i)
    neighbors = [set() for _ in edges]
    for group in hubs.values():
        for i in group:
            neighbors[i].update(group)
    return [{j: abs(edges[i][2]-edges[j][2]) for j in group if i != j}
            for i, group in enumerate(neighbors)]


def distances(graph, sources):
    """All distances from arbitrary initial costs. Zero lengths are allowed."""
    best = [inf]*len(graph)
    queue = []
    for u, cost in sources.items():
        if cost < best[u]:
            heappush(queue, (cost, u))
            best[u] = cost
    while queue:
        distance, u = heappop(queue)
        if distance != best[u]:
            continue
        for v, weight in graph[u].items():
            candidate = distance+weight
            if candidate < best[v]:
                best[v] = candidate
                heappush(queue, (candidate, v))
    return best


def verify_stations(model):
    """Rebuild the two observables and both arc tags from actual factors."""
    factors = model.target_factors()
    assert len(set(factors)) == len(factors)
    assert sum(len(f)-1 for f in factors) == 2*model.d-1
    assert all(f[-1] == 1 and f[0] != 0 for f in factors)
    assert all(f[1]**2 < 4*f[0] for f in factors if len(f) == 3)
    real_order = sorted((-f[0], i) for i, f in enumerate(factors) if len(f) == 2)
    tags, station_sets = [], set()
    for i, (_, _, z) in enumerate(model.edges):
        chosen = frozenset(model.station(i+1))
        assert chosen not in station_sets
        station_sets.add(chosen)
        first = second = degree = 0
        for k in sorted(chosen):
            f = factors[k]
            degree += len(f)-1
            second += first*f[-2]+(f[-3] if len(f) == 3 else 0)
            first += f[-2]
        assert degree == model.n
        if i == 0:
            root_sum = -first
            reference = Fraction(second)-z
        assert -first == root_sum and second-reference == z
        colors = [k in chosen for _, k in real_order]+[True]
        tags.append(tuple(tuple(colors[k] != colors[(k+1) % len(colors)]
                                for k in range(parity, len(colors), 2))
                          for parity in (0, 1)))
    graph = line_graph(model.edges)
    for i, (u, v) in enumerate(tags):
        for j, (a, b) in enumerate(tags[:i]):
            assert (u == a or v == b) == (j in graph[i])
    return root_sum, reference
