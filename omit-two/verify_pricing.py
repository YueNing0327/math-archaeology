"""Independent checks of the omit-two separation oracle; Python 3.11+."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from random import Random

from edge_pricing import find_violation, maximum_mean


def check(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def blank(n, value=0):
    return [[value]*n for _ in range(n)]


def excess(cycle, y, c):
    total = sum(y[u][v] for u, v in zip(cycle, cycle[1:] + cycle[:1]))
    if len(cycle) == len(y) - 2:
        a, b = sorted(set(range(len(y))) - set(cycle))
        total -= c[a][b]
    return total


def enumerate_optimum(y, c):
    n = len(y)
    record = None
    # All simple cycles, rooting each at its smallest vertex.
    for length in range(2, n + 1):
        for subset in combinations(range(n), length):
            for tail in permutations(subset[1:]):
                cycle = (subset[0],) + tail
                val = excess(cycle, y, c)
                if record is None or val * record[1] > record[0] * length:
                    record = (val, length)
    return Q(record[0], record[1]), record[1]


def verify(y, c, known=None, check_interface=True):
    expected = enumerate_optimum(y, c) if known is None else known
    optimum, cycle = maximum_mean(y, c)
    check(type(optimum) is Q and type(cycle) is tuple, "incorrect output types")
    check(2 <= len(cycle) <= len(y) and len(set(cycle)) == len(cycle)
          and all(type(v) is int and 0 <= v < len(y) for v in cycle),
          ("invalid simple cycle", cycle))
    check((optimum, len(cycle)) == expected, (expected, optimum, cycle))
    check(excess(cycle, y, c) == optimum * len(cycle), ("bad price", cycle))
    if check_interface:
        result = find_violation(y, c)
        check(result == (cycle if optimum > 0 else None), (cycle, result, optimum))
    return cycle


def exhaustive():
    edges = list(combinations(range(5), 2))
    for mask in range(1 << len(edges)):
        y, c = blank(5), blank(5)
        for i, (u, v) in enumerate(edges):
            y[u][v] = 1 if mask & (1 << i) else -1
            y[v][u] = -y[u][v]
            c[u][v] = c[v][u] = (mask + u + v) % 5
        verify(y, c)
    print("All 1,024 orientations on five points with varying fees: OK.")


def random_tables():
    rng = Random(50012)
    trials = 0
    for n, count in [(5, 28), (6, 23), (7, 12), (8, 4)]:
        for trial in range(count):
            y, c = blank(n), blank(n)
            for i in range(n):
                for j in range(n):
                    y[i][j] = Q(rng.randrange(-10, 8), rng.randrange(1, 6))
                    if i > j:
                        c[i][j] = c[j][i] = Q(rng.randrange(0, 13), rng.randrange(1, 6))
            verify(y, c)
            trials += 1
    print(f"{trials} exact rational price tables through n=8 vs all simple cycles: OK.")


def isolated(n, route, margin):
    """Only this simple cycle has no very negative edge. Add a large potential."""
    m = n - 2
    y, c = blank(n, -4*n), blank(n)
    for i, j in zip(route, route[1:] + route[:1]):
        y[i][j] = 1 if len(route) == m else Q(margin, len(route))
    if len(route) == m:
        u, v = sorted(set(range(n)) - set(route))
        c[u][v] = c[v][u] = m - margin
    potential = [(1 << (145 + i)) * (-1)**i for i in range(n)]
    for i in range(n):
        for j in range(n):
            y[i][j] += potential[i] - potential[j]
    return y, c


def isolated_cases():
    tested = 0
    eps = Q(1, 10**30)
    for n in range(5, 10):
        for length in range(2, n+1):
            # Include the case in which vertices 0 and 1 must both be omitted.
            route = tuple(reversed(range(n-length, n)))
            for val in (-eps, Q(0), eps):
                y, c = isolated(n, route, val)
                got = verify(y, c, (val/length, length))
                check(got == route[-1:]+route[:-1], (route, got))
                tested += 1
        # Test every omitted pair, not just the pair (0,1).
        for a, b in combinations(range(n), 2):
            route = tuple(i for i in range(n) if i != a and i != b)
            y, c = isolated(n, route, eps)
            check(verify(y, c, (eps/len(route), len(route))) == route, (a, b))
            tested += 1
    print(f"{tested} isolated cycles at exact thresholds or tiny margins: OK.")


def backtracking_trap():
    # A paid ring and a free attached two-cycle form an n-step positive
    # walk, although the simple-cycle inequalities hold. Put the attached
    # vertex at 0 as well, to test the cyclic boundary of the DP.
    for n in range(5, 10):
        m = n-2
        for leaf in [0, n-1]:
            y, c = blank(n, -2*n), blank(n)
            other = n-1 if leaf == 0 else n-2
            route = tuple(i for i in range(n) if i not in (leaf, other))
            for u, v in zip(route, route[1:] + route[:1]):
                y[u][v] = 1
            root = route[1]
            c[leaf][other] = c[other][leaf] = m
            y[leaf][root] = y[root][leaf] = 0
            walk = route[:2] + (leaf, root) + route[2:]
            check(len(walk) == n and excess(walk, y, c) == m, "trap setup")
            verify(y, c, (Q(0), 2))
    print("Immediate and wraparound reversal traps for n=5..9: OK.")


def larger():
    for n, length in [(16, 15), (24, 24), (32, 30)]:
        route = tuple(range(n-length, n))
        y, c = isolated(n, route, Q(1))
        check(verify(y, c, (Q(1, length), length), False) == route, "large case")
    print("Larger known optima n=16,24,32 with 145+ bit potentials: OK.")


def invalid():
    c = blank(5)
    c[0][1] = 1
    for y, fees in [(blank(4), blank(4)), (blank(5), c), (blank(5), blank(5, -1)),
                    (blank(5, 0.1), blank(5)), (blank(6), blank(5))]:
        try:
            find_violation(y, fees)
        except (ValueError, TypeError):
            continue
        raise AssertionError("invalid input accepted")


if __name__ == "__main__":
    invalid()
    exhaustive()
    random_tables()
    isolated_cases()
    backtracking_trap()
    larger()
    print("Exact normalized separation oracle: PASS.")
