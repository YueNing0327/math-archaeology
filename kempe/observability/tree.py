"""Exact small-tree design for tree.md. Python 3.11+, standard library.

Inputs use stations 1..n; edge (i, j, length) measures (x_i - x_j)/length.
Use integers, rational strings or Fraction objects. Enumerates all r-edge cuts.
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations


def rational(value):
    if type(value) not in (int, str, Fraction):
        raise ValueError("Use integers, rational strings or Fraction objects")
    return Fraction(value)


@dataclass(frozen=True)
class Cluster:
    stations: tuple
    # The center lies 'offset' from u toward v. A singleton has u == v.
    u: int
    v: int
    offset: Fraction
    cost: Fraction


@dataclass(frozen=True)
class Plan:
    cut_edges: tuple
    clusters: tuple
    weights: tuple  # normalized, in input edge order
    cost: Fraction

    @property
    def gamma_squared(self):
        return 1 / self.cost


def inertia(matrix):
    """(negative, zero, positive) via exact symmetric Schur complements."""
    matrix = [list(map(rational, row)) for row in matrix]
    neg = pos = 0
    while matrix:
        indices = range(len(matrix))
        pivot = next((i for i in indices if matrix[i][i]), None)
        if pivot is not None:
            p = matrix[pivot][pivot]
            neg += int(p < 0)
            pos += int(p > 0)
            rest = [i for i in indices if i != pivot]
            matrix = [[matrix[i][j] - matrix[i][pivot] * matrix[pivot][j] / p
                       for j in rest] for i in rest]
        else:
            pair = next(((i, j) for i, j in combinations(indices, 2) if matrix[i][j]), None)
            if pair is None:
                break
            # The pivot [[0,p],[p,0]] has one eigenvalue of each sign.
            a, b = pair
            p = matrix[a][b]
            neg += 1
            pos += 1
            rest = [i for i in indices if i not in pair]
            matrix = [[matrix[i][j] - (matrix[i][a] * matrix[b][j] +
                                       matrix[i][b] * matrix[a][j]) / p
                       for j in rest] for i in rest]
    return neg, len(matrix), pos


class Tree:
    def __init__(self, masses, edges):
        self.mu = {i: rational(m) for i, m in enumerate(masses, 1)}
        self.n = len(self.mu)
        self.edges = tuple((a, b, rational(length)) for a, b, length in edges)
        if self.n < 2 or min(self.mu.values()) <= 0 or len(self.edges) != self.n - 1:
            raise ValueError("Need n >= 2, n positive masses and n-1 edges")
        self.links = {i: [] for i in self.mu}
        for e, (a, b, length) in enumerate(self.edges):
            if (type(a) is not int or type(b) is not int or
                    a not in self.mu or b not in self.mu or a == b or length <= 0):
                raise ValueError("Expected vertices in 1..n and positive lengths")
            self.links[a].append((e, b, length))
            self.links[b].append((e, a, length))
        self.dist = {i: self.reachable(i, ()) for i in self.mu}
        if len(self.dist[1]) != self.n:
            raise ValueError("The n-1 edges must connect all stations")

    def reachable(self, start, cuts):
        distance = {start: Fraction(0)}
        pending = [start]
        while pending:
            i = pending.pop()
            for e, j, length in self.links[i]:
                if e not in cuts and j not in distance:
                    distance[j] = distance[i] + length
                    pending.append(j)
        return distance

    def cluster(self, nodes, budgets):
        if len(nodes) == 1:
            i = nodes[0]
            return Cluster(nodes, i, i, Fraction(0), Fraction(0))
        inside = [(e, a, b, length) for e, (a, b, length) in enumerate(self.edges)
                  if a in nodes and b in nodes]
        mass = sum(self.mu[i] for i in nodes)
        best = None
        d = self.dist
        for _, a, b, length in inside:
            sign = {i: 1 if d[i][a] < d[i][b] else -1 for i in nodes}
            raw = -sum(self.mu[i] * d[i][a] * sign[i] for i in nodes) / mass
            t = min(length, max(raw, Fraction(0)))
            radii = {i: d[i][a] + sign[i] * t for i in nodes}
            cost = sum(self.mu[i] * radii[i]**2 for i in nodes)
            if best is None or cost < best.cost:
                best = Cluster(nodes, a, b, t, cost)
                chosen = radii
        for e, a, b, length in inside:
            # Coordinate of the projection of the center onto edge ab.
            offset = (chosen[a] - chosen[b] + length) / 2
            assert 0 <= offset <= length
            budgets[e] = sum(self.mu[i] * chosen[i] *
                             (offset if d[i][a] < d[i][b] else length - offset)
                             for i in nodes)
            assert budgets[e] > 0
        assert sum(budgets[e] for e, *_ in inside) == best.cost
        return best

    def plan(self, cuts):
        """Make a design for the given zero-based indices of edges to drop."""
        cuts = tuple(sorted(cuts))
        if (len(set(cuts)) != len(cuts) or len(cuts) >= self.n - 1
                or any(type(e) is not int or not 0 <= e < self.n - 1 for e in cuts)):
            raise ValueError("Cut distinct edge indices and retain at least one edge")
        remaining = set(self.mu)
        budgets = [Fraction(0)] * (self.n - 1)
        clusters = []
        while remaining:
            nodes = tuple(sorted(self.reachable(min(remaining), cuts)))
            remaining.difference_update(nodes)
            clusters.append(self.cluster(nodes, budgets))
        cost = sum(c.cost for c in clusters)
        assert cost == sum(budgets) > 0
        return Plan(tuple(self.edges[e][:2] for e in cuts), tuple(clusters),
                    tuple(u / cost for u in budgets), cost)

    def optimum(self, r):
        if type(r) is not int or not 0 <= r <= self.n - 2:
            raise ValueError("Need 0 <= r <= n-2")
        return min((self.plan(cuts) for cuts in combinations(range(self.n-1), r)),
                   key=lambda plan: plan.cost)

    def signs_at(self, weights, threshold):
        """Inertia of L(weights) - threshold * M; weights need not sum to one."""
        level = rational(threshold)
        rows = [[Fraction(0)] * self.n for _ in self.mu]
        for i in self.mu:
            rows[i-1][i-1] = -level * self.mu[i]
        for (a, b, length), weight in zip(self.edges, weights, strict=True):
            c = rational(weight) / length**2
            assert c >= 0
            rows[a-1][a-1] += c
            rows[b-1][b-1] += c
            rows[a-1][b-1] -= c
            rows[b-1][a-1] -= c
        return inertia(rows)

    def check(self, plan):
        b = len(plan.clusters)
        assert sum(plan.weights) == 1
        assert self.signs_at(plan.weights, 0) == (0, b, self.n-b)
        neg, zero, _ = self.signs_at(plan.weights, plan.gamma_squared)
        assert neg == b and zero >= 1


def verify_seven():
    tree = Tree([1]*7, [(1, 4, 1), (1, 5, 1), (1, 3, 1),
                        (2, 3, 1), (2, 6, 1), (2, 7, 1)])
    plans = [tree.plan((e,)) for e in range(6)]
    for plan in plans:
        tree.check(plan)
    costs = [p.cost for p in plans]
    assert costs == [Fraction(40, 3)]*2 + [5, 5] + [Fraction(40, 3)]*2
    best = tree.optimum(1)
    assert best.gamma_squared == Fraction(1, 5)
    alternative = tuple(Fraction(w, 10) for w in (2, 2, 1, 1, 2, 2))
    assert sum(alternative) == 1
    assert tree.signs_at(alternative, 0) == (0, 1, 6)
    assert tree.signs_at(alternative, best.gamma_squared) == (2, 3, 2)
    print("Six cut costs:", ", ".join(map(str, costs)))
    print("Gamma^2 =", best.gamma_squared, "optimal ranks 5 and 6")
    print("Rank-5 cut:", best.cut_edges, "weights:", ", ".join(map(str, best.weights)))
    for j, cluster in enumerate(best.clusters, 1):
        print(f"Cluster {j}: {cluster.stations}, center {cluster.u}->{cluster.v}"
              f" offset {cluster.offset}, cost {cluster.cost}")


def verify_other_trees():
    # A separate variance formula for paths, including nonintegral mass and length.
    path = Tree([2, "3/7", 5, 1, 3, 2],
                [(1, 2, 1), (3, 2, 4), (4, 3, "1/2"), (4, 5, 1), (5, 6, 3)])
    tree = Tree([1, 3, 4, 1, "3/5", 2, 3, 1],
                [(1, 2, 2), (2, 3, 1), (4, 2, "4/9"), (4, 5, 2),
                 (4, 6, 1), (6, 7, 3), (8, 6, 2)])
    count = 0
    for graph in (path, tree):
        for r in range(graph.n - 1):
            for cuts in combinations(range(graph.n - 1), r):
                plan = graph.plan(cuts)
                graph.check(plan)
                if graph is path:
                    for c in plan.clusters:
                        mu, z = path.mu, path.dist[1]
                        mean = sum(mu[i]*z[i] for i in c.stations) / sum(mu[i] for i in c.stations)
                        assert c.cost == sum(mu[i]*(z[i]-mean)**2 for i in c.stations)
                count += 1
    assert count == 158
    print("All nonempty retained forests: weighted path and branching tree:", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    verify_seven()
    verify_other_trees()
