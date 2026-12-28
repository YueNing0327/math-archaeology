"""Cluster leading-cost certificates; see cluster.md.

Run with standard Python 3.11+, without -O. All polynomial and quadratic
calculations are exact. Square roots are enclosed by outward integer bounds.
"""
from fractions import Fraction as F
from functools import reduce
from itertools import product
from math import isqrt


def times(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def multiply(factors):
    return reduce(times, factors, [1])


def polynomial(roots):
    return multiply([[-r, 1] for r in roots])


def at(p, x):
    return sum(c*x**i for i, c in enumerate(p))


def remainder(p, q):
    assert q[-1] == 1
    c = p[:]
    for k in reversed(range(len(c)-len(q)+1)):
        a = c[k+len(q)-1]
        for j, b in enumerate(q):
            c[k+j] -= a*b
    return (c+[0]*len(q))[:len(q)-1]


def idempotents(factors):
    """CRT idempotents for distinct real linear factors and conjugate pairs."""
    for i, q in enumerate(factors):
        p = multiply(factors[:i]+factors[i+1:])
        if len(q) == 2:
            inv = [F(1, remainder(p, q)[0])]
        else:
            a, b = remainder(p, q)
            c, d = remainder([0]+p, q)
            inv = [F(d, a*d-b*c), F(-b, a*d-b*c)]
        L = times(p, inv)
        for j, h in enumerate(factors):
            assert remainder(L, h) == [int(j == i)]+[0]*(len(h)-2)
        yield L


def tangent(zA, zB, LA, LB):
    n = len(zA)
    assert len(zB) == n
    X = LA+[0]*(n-len(LA))
    Y = LB+[0]*(n-len(LB))
    col = [F(zA[i]*Y[j]+zA[j]*Y[i]-X[i]*zB[j]-X[j]*zB[i], 2)
           for i in range(n) for j in range(n)]
    assert not any(sum(col[k] for k in range(n*n) if k//n+k%n == t)
                   for t in range(2*n-1))
    return col


def geometry(real, conjugate, red, blue):
    """Real roots, upper roots (u,v) = u+i*v, and roots of A and B."""
    assert len(red) == len(blue) and red
    assert all(v > 0 for u, v in conjugate)
    assert len(set(real+red+blue)) == len(real+red+blue)
    assert len(set(conjugate)) == len(conjugate)
    factors = [[-r, 1] for r in real] + [[u*u+v*v, -2*u, 1] for u, v in conjugate]
    z = multiply(factors)
    A, B = polynomial(red), polynomial(blue)
    signs = [1 if at(A, r)*at(B, r) > 0 else -1 for r in real]+[0]*len(conjugate)
    columns = [tangent(times(z, A), times(z, B), times(L, A), times(L, B))
               for L in idempotents(factors)]
    gram = [[sum(x*y for x, y in zip(left, right)) for right in columns]
            for left in columns]
    return signs, gram


def combine(*pairs):
    """Sum scale * vector, with zero padding."""
    size = max(len(vec) for _, vec in pairs)
    return [sum(k*vec[i] for k, vec in pairs if i < len(vec)) for i in range(size)]


def dot(x, y):
    assert len(x) == len(y)
    return sum(a*b for a, b in zip(x, y))


def sym(x, y, n):
    x, y = list(x)+[0]*(n-len(x)), list(y)+[0]*(n-len(y))
    return [F(x[i]*y[j]+x[j]*y[i], 2) for i in range(n) for j in range(n)]


def division(p, q):
    """Exact division by a monic polynomial, coefficients in ascending order."""
    assert q[-1] == 1
    c = p[:]
    result = [0]*max(1, len(c)-len(q)+1)
    for k in reversed(range(len(c)-len(q)+1)):
        result[k] = c[k+len(q)-1]
        for j, b in enumerate(q):
            c[k+j] -= b*result[k]
    assert not any(c)
    return result


def read(matrix):
    n = isqrt(len(matrix))
    assert n*n == len(matrix)
    return [sum(row for k, row in enumerate(matrix) if k//n+k%n == i)
            for i in range(2*n-1)]


def jets(z, A, B, L):
    """Check the expansion through second order after fixing the red factor."""
    m = len(z)-1
    n = len(z)+len(A)-1
    M = division(combine((F(1, 2), times(L, L)), (-F(1, 2), [1])), z)
    assert len(L) <= m and len(M) <= m
    zA, zB = times(z, A), times(z, B)
    red = [zA, times(L, A), times(M, A)]
    blue = [zB, times([-x for x in L], B), times(M, B)]
    T = tangent(zA, zB, red[1], times(L, B))
    U = combine((1, sym(red[1], times(L, B), n)), (-1, sym(red[2], zB, n)),
                (-1, sym(zA, blue[2], n)))
    assert T == combine(*[(-1, sym(red[i], blue[1-i], n)) for i in range(2)])
    assert U == combine(*[(-1, sym(red[i], blue[2-i], n)) for i in range(3)])
    assert not any(read(T))
    assert not any(combine((1, read(U)), (-1, times(A, B))))
    return T, U


def second_example():
    z = polynomial([0, 1])
    A, B = polynomial([2]), polynomial([3])
    t0, u0 = jets(z, A, B, [1])
    t1, u1 = jets(z, A, B, [-1, 2])
    dt = combine((1, t1), (-1, t0))
    du = combine((1, u1), (-1, u0))
    print("Second order:", dot(dt, dt), dot(dt, du), dot(du, du))
    assert (dot(dt, dt), dot(dt, du)) == (16, 104)


def edge_table(signs, gram):
    """States in binary order, first listed root at the most significant bit."""
    states = tuple(product((-1, 1), repeat=len(signs)))
    edges = {}
    for i, x in enumerate(states):
        for j, y in enumerate(states[:i]):
            diff = [a-b for a, b in zip(x, y)]
            cost = dot(diff, [dot(row, diff) for row in gram])
            assert cost > 0
            types = {k for k, value in zip(signs, diff) if k and value}
            if len(types) <= 1:
                edges[i, j] = edges[j, i] = cost
    return states, edges


def mixed_example():
    signs, gram = geometry([-1, 1], [], [0], [2])
    assert signs == [1, -1]
    assert gram == [[4, -2], [-2, 4]]
    states, edges = edge_table(signs, gram)
    assert (0, 3) not in edges and len(edges) == 8
    assert set(edges.values()) == {F(16)}
    assert sum(4*x for row in gram for x in row) == 16
    print("Mixed real signs: chord 4, shortest allowed path 8.")


SCALE = 10**12


def root_floor(value):
    return isqrt((SCALE*SCALE*value.numerator)//value.denominator)


def path_bounds(edges, path):
    lower = sum(root_floor(edges[e]) for e in zip(path, path[1:]))
    return lower, lower+len(path)-1


def shortest_floor(edges, start, end, deleted):
    """Dijkstra on the lower rounded graph. Verify distances as potentials."""
    weights = {e: root_floor(c) for e, c in edges.items() if e != deleted}
    nodes = {i for i, j in weights}
    todo, dist = set(nodes), {start: 0}
    while todo:
        _, u = min((dist[i], i) for i in todo if i in dist)
        todo.remove(u)
        for v in todo:
            if (u, v) in weights:
                new = dist[u]+weights[u, v]
                dist[v] = min(new, dist.get(v, new))
    assert dist[start] == 0
    assert all(dist[v] <= dist[u]+c for (u, v), c in weights.items())
    return dist[end]


def decimal(n):
    return f"{n//SCALE}.{n%SCALE:012d}"


def complex_example():
    signs, gram = geometry([-2, -1, 2], [(2, 2)], [-3], [0])
    assert signs == [-1, -1, 1, 0]
    states, edges = edge_table(signs, gram)
    start, end = 8, 15
    assert (start, end) not in edges
    direct = [a-b for a, b in zip(states[start], states[end])]
    chord2 = dot(direct, [dot(row, direct) for row in gram])
    assert chord2 == F(28575747, 800)
    # All paths with exactly two steps.
    two = {i: path_bounds(edges, [start, i, end]) for i in range(len(states))
           if (start, i) in edges and (i, end) in edges}
    assert set(two) == {10, 11, 12, 13}
    via = [edges[start, 10], edges[10, end]]
    assert via == [F(151243, 32), F(9139303, 200)]
    assert via == [edges[13, end], edges[start, 13]]
    assert two[10][1] < min(two[11][0], two[12][0])
    # Every alternative simple path must omit a directed edge of this one.
    path = (start, 1, 2, end)
    links = list(zip(path, path[1:]))
    squares = [edges[e] for e in links]
    assert squares == [F(62314587, 135200), F(295227163, 135200), F(1112395, 32)]
    lo, hi = path_bounds(edges, path)
    lower_alt = min(shortest_floor(edges, start, end, e) for e in links)
    assert hi < lower_alt
    assert two[10][0]*10 > hi*11
    print(f"Complex pair: {len(states)} vertices and {len(edges)//2} undirected edges.")
    print("Unique shortest path:", " -> ".join(f"{u:04b}" for u in path))
    print("Squared costs:", ", ".join(map(str, squares)))
    print(f"Length in [{decimal(lo)}, {decimal(hi)}].")
    print(f"Any other simple path >= {decimal(lower_alt)}.")
    print(f"Best two-step path in [{decimal(two[10][0])}, {decimal(two[10][1])}].")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    mixed_example()
    second_example()
    complex_example()
