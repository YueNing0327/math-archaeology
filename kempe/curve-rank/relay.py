"""Exact certificates for the relay family in relay.md.

Standard Python 3.11+, without -O. Coefficients are in ascending order.
All squared costs are rational. Each square root is enclosed by two
successive multiples of 10**-12 using integer arithmetic.
"""
from fractions import Fraction as F
from itertools import product

if __package__:
    from . import cluster
else:
    import cluster


def relay_columns(N, h):
    p, q = (N+1)//2, N//2
    assert N >= 2 and 0 < q*h < 2
    roots = [-j*h for j in range(1, p+1)] + [j*h for j in range(1, q+1)]
    factors = [[-a, 1] for a in roots] + [[h*h, 0, 1]]
    z = cluster.multiply(factors)
    basis = [cluster.multiply(factors[:i]+factors[i+1:]) for i in range(N)]
    basis.append([0]+cluster.polynomial(roots))
    C = cluster.combine(*[(1, L) for L in basis])
    m, n = N+2, N+4
    A, B = [0, 1], [-2, 1]
    signs = [1 if a*(a-2) > 0 else -1 for a in roots]+[0]
    assert signs == [1]*p+[-1]*q+[0]
    zA, zB = cluster.times(z, A), cluster.times(z, B)
    columns = []
    for i, L in enumerate(basis):
        assert len(L) == m and L[-1] == 1
        for j, factor in enumerate(factors):
            residue = cluster.remainder(L, factor)
            assert bool(any(residue)) == (i == j)
            if i == j:
                assert residue == cluster.remainder(C, factor)
        T = cluster.tangent(zA, zB, cluster.times(L, A), cluster.times(L, B))
        assert T == cluster.combine((2, cluster.sym(z, [0]+L, n)),
                                    (-2, cluster.sym([0]+z, L, n)))
        columns.append(T)

    # Two orthogonal projections, represented by total degrees 2m and 2m-1.
    def layer(T, degree):
        return [x if k//n+k%n == degree else 0 for k, x in enumerate(T)]

    top = [0]*(n*n)
    top[m*n+m] = 2
    top[(m-1)*n+m+1] = top[(m+1)*n+m-1] = -1
    second = [0]*(n*n)
    second[(m-1)*n+m] = second[m*n+m-1] = 1
    second[(m-2)*n+m+1] = second[(m+1)*n+m-2] = -1
    assert cluster.dot(top, top) == 6 and cluster.dot(second, second) == 4
    for T in columns:
        assert layer(T, 2*m) == top
    for a, T in zip(roots, columns[:-1]):
        diff = cluster.combine((1, T), (-1, columns[-1]))
        assert layer(diff, 2*m-1) == [a*x for x in second]
    return signs, columns


def route(signs, columns, steps):
    """Flip one nonempty batch per step; only the last carrier flip is optional."""
    N = len(signs)-1
    assert 2 <= steps <= N
    p, q = (N+1)//2, N//2
    states = [tuple([-s for s in signs[:-1]]+[1])]
    costs = []
    variation = 0
    for k in range(steps):
        offset, size = (p, q) if k % 2 else (0, p)
        first = offset+k//2
        stop = offset+size if k+2 >= steps else first+1
        assert first < stop
        current = list(states[-1])
        for i in range(first, stop):
            assert current[i] == -current[-1] == -signs[i]
            current[i] *= -1
        if k+1 < steps or (N-steps) % 2 == 0:
            current[-1] *= -1
        variation += abs(sum(current)-sum(states[-1]))//2
        delta = cluster.combine(*[(a-b, T) for a, b, T in zip(current, states[-1], columns)])
        costs.append(cluster.dot(delta, delta))
        states.append(tuple(current))
    assert states[-1] == tuple(signs[:-1]+[(-1)**N])
    assert variation == 2*((N-steps+1)//2)
    return states, costs


def walk_bounds(states, edges, start, end):
    """Lower bounds for walks of every relevant length using min-plus DP."""
    weights = {e: cluster.root_floor(c) for e, c in edges.items()}
    assert min(weights.values()) > 0
    # A shortest walk is simple, since every edge has positive weight.
    dist = {start: 0}
    lower = {}
    for length in range(1, len(states)):
        new = {}
        for (u, v), weight in weights.items():
            if u in dist:
                d = dist[u]+weight
                new[v] = min(d, new.get(v, d))
        dist = new
        if end in dist:
            lower[length] = dist[end]
    return lower


def check_lengths(signs, columns, path, costs):
    gram = [[cluster.dot(X, Y) for X in columns] for Y in columns]
    states, edges = cluster.edge_table(signs, gram)
    indices = [states.index(x) for x in path]
    assert [edges[e] for e in zip(indices, indices[1:])] == costs
    print(f"Graph: {len(states)} states, {len(edges)//2} undirected edges.")
    print("Route:", " -> ".join(f"{i:0{len(signs)}b}" for i in indices))
    lower = walk_bounds(states, edges, indices[0], indices[-1])
    N = len(costs)
    lo, hi = cluster.path_bounds(edges, indices)
    other = min((d, k) for k, d in lower.items() if k != N)
    print(f"Smallest lower bound for other step counts: {cluster.decimal(other[0])}"
          f" ({other[1]} steps).")
    assert lower[N] == lo and other[0] > hi


def one_side(columns, carrier):
    """Relax the shared carrier bit: a step changes the bit count by at most 1.

    Bits measure progress from start (0) to end (1) on either side.
    """
    r = len(columns)
    states = list(product((0, 1), repeat=r))
    vectors = [cluster.combine((2, T), (-2, carrier)) for T in columns]
    gram = [[cluster.dot(X, Y) for X in vectors] for Y in vectors]
    edges = {}
    for x in states:
        for y in states:
            if x != y and abs(sum(x)-sum(y)) <= 1:
                delta = [a-b for a, b in zip(x, y)]
                edges[x, y] = cluster.dot(delta, [cluster.dot(row, delta) for row in gram])
    lower = walk_bounds(states, edges, states[0], states[-1])
    # An r-step walk must visit each level exactly once. Compare all these
    # walks, treating permutations of the same list of squares as exact ties.
    levels = [[x for x in states if sum(x) == k] for k in range(r+1)]
    paths = list(product(*levels))

    def squares(path):
        return sorted(edges[e] for e in zip(path, path[1:]))

    best = min(paths, key=lambda path: cluster.path_bounds(edges, path))
    lo, hi = cluster.path_bounds(edges, best)
    assert lo == lower[r]
    assert all(cost > hi for k, cost in lower.items() if k != r)
    tied = [path for path in paths if squares(path) == squares(best)]
    assert all(cluster.path_bounds(edges, path)[0] > hi for path in paths if path not in tied)
    return best, len(tied), [edges[e] for e in zip(best, best[1:])]


def optimal_route(signs, columns):
    """Interleave the two shortest projected paths to attain both lower bounds."""
    N = len(signs)-1
    p = (N+1)//2
    left, left_count, left_cost = one_side(columns[:p], columns[-1])
    right, right_count, right_cost = one_side(columns[p:-1], columns[-1])
    path = []
    for k in range(N+1):
        x = tuple(2*b-1 for b in left[(k+1)//2])
        y = tuple(1-2*b for b in right[k//2])
        path.append(x+y+((-1)**k,))
    assert path[0] == tuple([-s for s in signs[:-1]]+[1])
    assert path[-1] == tuple(signs[:-1]+[(-1)**N])
    costs = []
    for k, (x, y) in enumerate(zip(path, path[1:])):
        assert sum(x) == sum(y)
        assert {s for a, b, s in zip(x, y, signs) if a != b and s} == {(-1)**k}
        delta = cluster.combine(*[(a-b, T) for a, b, T in zip(x, y, columns)])
        costs.append(cluster.dot(delta, delta))
    assert costs[::2] == left_cost and costs[1::2] == right_cost
    return path, costs, left_count*right_count


def certificate(N, h):
    signs, columns = relay_columns(N, h)
    for k in range(2, N):
        route(signs, columns, k)
    path, costs = route(signs, columns, N)
    lo = sum(map(cluster.root_floor, costs))
    hi = lo+N
    p, q = (N+1)//2, N//2
    balanced = 2*h*(p*(p+1)+q*(q+1))
    assert balanced*cluster.SCALE <= lo < hi < cluster.root_floor(F(24))
    print(f"N={N}: balanced >= {balanced}, route in "
          f"[{cluster.decimal(lo)}, {cluster.decimal(hi)}].")
    best, squares, count = optimal_route(signs, columns)
    optimum = sum(map(cluster.root_floor, squares))
    if N <= 4:
        assert sorted(costs) == sorted(squares)
    else:
        assert optimum+N < lo
    print(f"  {count} shortest {N}-step path(s), length in "
          f"[{cluster.decimal(optimum)}, {cluster.decimal(optimum+N)}].")
    if N == 5:
        print("  Example:", " -> ".join("".join("+" if x > 0 else "-" for x in state)
                                      for state in best))
    if N == 4:
        check_lengths(signs, columns, path, costs)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    print("h=1/1000. Every non-balanced edge costs at least sqrt(24) >=",
          cluster.decimal(cluster.root_floor(F(24))))
    for count in range(2, 9):
        certificate(count, F(1, 1000))
