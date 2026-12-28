"""Exact checks of the no-repeat Lie polynomial. No third-party packages."""
from functools import lru_cache
from itertools import permutations
from fractions import Fraction
from math import prod

from verify_ring_bridge_poles import comm, polynomial, response, zeros, require


def shape(labels):
    if len(labels) == 1:
        return [(1, labels)], []
    k = len(labels)//2
    aa, a_nodes = shape(labels[:k])
    bb, b_nodes = shape(labels[k:])
    orders = []
    for s, a in aa:
        for t, b in bb:
            orders.extend(((s*t, a+b), (-s*t, b+a)))
    return orders, [(labels, labels[:k])] + a_nodes + b_nodes


def polynomial_factors(n, nodes, intervals, values, path):
    indices = tuple(range(n))

    def indicator(group):
        return tuple(int(i in group) for i in indices)

    factors = [indicator(group) for group in intervals]
    for whole, left in nodes:
        u, k, v = (path[whole[0]], path[left[-1]+1], path[whole[-1]+1])
        if len(whole) == n:
            choices = [(0, i, j) for i, j in permutations(range(1, n+1), 2)]
        else:
            choices = [(u, i, v) for i in range(n+1) if i not in (u, v)]
        for a, b, c in choices:
            total = values[a]-values[c]
            for first in [values[a]-values[b], values[b]-values[c]]:
                if (a, b, c) == (u, k, v) and first == values[u]-values[k]:
                    continue
                factors.append(tuple(total*i-first*j
                                     for i, j in zip(indicator(left), indicator(whole))))
    require(len(factors) <= 4*n**4+4*n**2, "degree")
    return factors


def evaluate(factors, x):
    value = 1
    for factor in reversed(factors):
        value *= sum(a*b for a, b in zip(factor, x))
        if not value:
            break
    return value


def expand(factors, n):
    poly = {(0,)*n: 1}
    for factor in factors:
        newer = {}
        for term, c in poly.items():
            for i, a in enumerate(factor):
                if a:
                    key = term[:i]+(term[i]+1,)+term[i+1:]
                    newer[key] = newer.get(key, 0)+a*c
        poly = {k: v for k, v in newer.items() if v}
    return poly


def direct(e, f, poly):
    @lru_cache(None)
    def ad(k):
        return f if k == 0 else comm(e, ad(k-1))

    @lru_cache(None)
    def bracket(term):
        if len(term) == 1:
            return ad(term[0])
        k = len(term)//2
        return comm(bracket(term[:k]), bracket(term[k:]))

    out = [[0]*len(e) for _ in e]
    for term, value in poly.items():
        for row, data in zip(out, bracket(term)):
            for j, x in enumerate(data):
                row[j] += x*value
    return tuple(map(tuple, out))

def check(n):
    labels = tuple(range(n))
    orders, nodes = shape(labels)
    require(len({pi for _, pi in orders}) == len(orders) == 2**(n-1), "leaf orders")
    intervals = {frozenset(pi[i:j]) for _, pi in orders
                 for i in range(n) for j in range(i+1, n+1)}
    values = [0]+[10**i+1 for i in range(1, n+1)]
    vertices = range(n+1)
    ratios = [Fraction(values[i], values[j]) for i, j in permutations(range(1, n+1), 2)]
    require(len(set(ratios + [1-r for r in ratios])) == 2*n*(n-1), "ratios")
    require(len({values[i]-values[j] for i, j in permutations(vertices, 2)}) == n*(n+1),
            "differences")
    for end in range(1, n+1):
        target = (0,)+tuple(i for i in range(1, n+1) if i != end)+(end,)
        factors = polynomial_factors(n, nodes, intervals, values, target)
        hits = []
        for tail in permutations(range(1, n+1)):
            path = (0,)+tail
            differences = [values[i]-values[j] for i, j in zip(path, tail)]
            for sign, pi in orders:
                x = [0]*n
                for i, diff in zip(pi, differences):
                    x[i] = diff
                value = evaluate(factors, x)
                if value:
                    hits.append((path, pi, sign, value))
        require([v[:3] for v in hits] == [(target, labels, 1)], ("unique", n, end))
        if n <= 3:
            poly = expand(factors, n)
            e = tuple(tuple(values[i]*int(i == j) for j in vertices) for i in vertices)
            f = tuple(tuple((i+j+1)*int(j > 0) for j in vertices) for i in vertices)
            expected = hits[0][3]*prod(f[i][j] for i, j in zip(target, target[1:]))
            got = direct(e, f, poly)
            require(got == tuple(tuple(expected*int(i == 0 and j == end)
                                        for j in vertices) for i in vertices), "direct expansion")
            for size in range(2, n+2):
                top = polynomial([1]*size)
                bottom = polynomial([-i for i in range(1, size+1)])
                real = direct(response(top, bottom, 3), response(top, bottom, 5), poly)
                require(real[1:] == zeros(size)[1:], "lower block")
                if size <= n:
                    require(real == zeros(size), "smaller model")
    print("PASS: n =", n, "intervals", len(intervals), "all endpoints isolated")


if __name__ == "__main__":
    for size in range(1, 7):
        check(size)
