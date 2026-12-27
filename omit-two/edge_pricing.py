"""Exact separation for the omit-two cycle inequalities. Python 3.11+.

find_violation(y, c) returns a tuple of distinct 0-based vertices, with
its closing edge implicit, or None.  maximum_mean(y, c) always returns
(Fraction, cycle), even when the optimum is negative.  The objective is
(y(C) - fee(C)) / len(C); among maximizers we return a shortest one.
It is not the unnormalized longest-cycle problem.

Inputs: square matrices, n >= 5, entries int or Fraction.  Edge prices
y[i][j] can have either sign.  Pair prices c[i][j] must be symmetric
and nonnegative.  Diagonals are unused.  Only simple cycles of length
n-2 pay a fee, indexed by the two omitted vertices. Two-cycles count.

O(n**5) arithmetic operations, O(n**2) working storage, not counting
integer bit lengths.  Clearing denominators first is optional in theory.
The ordinary fixed-start DPs use O(n**3) operations per omitted pair;
the full-length nonbacktracking DP uses O(n**4) in all.
"""
from fractions import Fraction
from itertools import combinations
from math import lcm


def _integers(y, c):
    n = len(y)
    if n < 5 or len(c) != n or any(len(row) != n for a in (y, c) for row in a):
        raise ValueError("expected two square matrices of the same order n >= 5")
    scale = 1
    for a in (y, c):
        for row in a:
            for x in row:
                if type(x) not in (int, Fraction):
                    raise TypeError("matrix entries must be int or Fraction")
                scale = lcm(scale, x.denominator)
    if any(c[i][j] != c[j][i] or c[i][j] < 0 for i, j in combinations(range(n), 2)):
        raise ValueError("off-diagonal pair prices must be symmetric and nonnegative")

    def scaled(a):
        return [[int(value * scale) for value in row] for row in a]

    return scaled(y), scaled(c), scale


def _trace(node):
    route = []
    while node is not None:
        vertex, node = node
        route.append(vertex)
    return tuple(reversed(route))


def _ordinary(y, vertices, charged):
    """Best returns, excluding the initial vertex from the interior.

    The start is the smallest member of vertices. A simple cycle is
    represented at its own minimum. In the charged call we only need
    the final length. In the free call we never return a paid length
    or the full length (which needs the extra nonbacktracking test).
    """
    start, inner = vertices[0], vertices[1:]
    n = len(y)
    limit = n - 2 if charged else min(len(vertices), n - 1)
    root = (start, None)
    # Endpoint -> (price, reversed linked list).
    states = {j: (y[start][j], (j, root)) for j in inner}
    for length in range(2, limit + 1):
        if (length == n - 2) == charged:
            last = max(states, key=lambda i: states[i][0] + y[i][start])
            cost, node = states[last]
            yield cost + y[last][start], _trace(node)
        if length == limit:
            break
        following = {}
        for j in inner:
            best = None
            for i, (cost, node) in states.items():
                if i == j:
                    continue
                value = cost + y[i][j]
                if best is None or value > best:
                    best, parent = value, node
            following[j] = (best, (j, parent))
        states = following


def _full(y):
    """Root 0, fixed second vertex, no cyclic immediate reversals.

    For each endpoint j, retain the best two prices with DIFFERENT
    penultimate vertices. A successor k rules out only one of them.
    Each retained record points to a prefix at the preceding layer:
    at most 2*n such records per layer, n layers per second vertex.
    """
    n = len(y)
    inner = range(1, n)
    for first in inner:
        states = {first: [(y[0][first], (first, (0, None)))]}
        for _ in range(n - 2):
            following = {}
            for j, candidates in states.items():
                blocked = candidates[0][1][1][0]
                row = y[j]
                for k in inner:
                    if k == j or (k == blocked and len(candidates) == 1):
                        continue
                    price, node = candidates[int(k == blocked)]
                    value = price + row[k]
                    # This j offers only one candidate to k. Every
                    # previously stored candidate came from a different j.
                    top = following.setdefault(k, [])
                    if not top or value > top[0][0]:
                        top[1:] = top[:1]
                        top[0:1] = [(value, (k, node))]
                    elif len(top) == 1 or value > top[1][0]:
                        top[1:] = [(value, (k, node))]
            states = following
        # Internal nodes are nonzero, so the last edge cannot retrace
        # its predecessor. At the root the last and first must differ.
        last = max((j for j in states if j != first),
                   key=lambda j: states[j][0][0] + y[j][0])
        cost, node = states[last][0]
        yield cost + y[last][0], _trace(node)


def _prices(y, c):
    n = len(y)
    for first in range(n - 1):
        yield from _ordinary(y, range(first, n), False)
    for a, b in combinations(range(n), 2):
        vertices = [i for i in range(n) if i != a and i != b]
        for price, route in _ordinary(y, vertices, True):
            yield price - c[a][b], route
    yield from _full(y)


def maximum_mean(y, c):
    """Return the exact maximum excess per arc and a shortest maximizer.

    Every simple cycle occurs in the relaxed walks. If a walk repeats
    a vertex, cut at that repetition. Both pieces have length >= 2
    (>= 3 at full length), so both are shorter than n-2. Splitting
    further produces only free simple cycles. Their length-weighted
    average score is at least the walk's mean after any nonnegative
    fee. Thus a shortest maximizing walk is already a simple cycle.
    """
    weights, fees, scale = _integers(y, c)
    best, cycle = None, None
    for value, route in _prices(weights, fees):
        if best is None:
            best, cycle = value, route
        else:
            difference = value * len(cycle) - best * len(route)
            if difference > 0 or (difference == 0 and len(route) < len(cycle)):
                best, cycle = value, route
    if len(cycle) != len(set(cycle)):
        raise ArithmeticError("shortest maximizer is not simple")
    return Fraction(best, scale * len(cycle)), cycle


def find_violation(y, c):
    """Return a violating simple cycle (0-based, no closing repeat) or None."""
    value, cycle = maximum_mean(y, c)
    return cycle if value > 0 else None
