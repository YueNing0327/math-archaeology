"""Cross-check cycle peeling, permutations, subset DP and exact primal/dual LP."""
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations
import json
from random import Random
from common import bounds, bounds_dp, cycles, decompose, example, parse, require, solve, verify


def flow(n, weighted_routes):
    q = [[Q(0)] * n for _ in range(n)]
    for v, w in weighted_routes:
        for i, j in zip(v, v[1:] + v[:1]):
            q[i][j] += w
    return q


def check_peeling(q):
    n = len(q)
    residue = [row[:] for row in q]
    scored = count = 0
    for route, w in decompose(q):
        count += 1
        require(w > 0 and 2 <= len(route) == len(set(route)) <= n, "invalid peel")
        if len(route) == n - 1:
            scored += 1
            require(sum(bool(x) for row in residue for x in row) <= 3 * (n - 1),
                    "too many arcs at scoring time")
            for i, successor in zip(route, route[1:] + route[:1]):
                require(not any(residue[i][j] for j in route if j != successor),
                        "peeled a charged cycle with a live internal chord")
        deleted = False
        for i, j in zip(route, route[1:] + route[:1]):
            residue[i][j] -= w
            require(residue[i][j] >= 0, "negative residual")
            deleted |= residue[i][j] == 0
        require(deleted, "peel deleted no arc")
    require(count <= n * (n - 1) and scored <= 3 * (n - 1)
            and not any(map(any, residue)), "incorrect decomposition")


def direct(q):
    check_peeling(q)
    # Use (1) for both maxima. In particular this does not assume symmetry.
    n = len(q)
    U = [Q(0)] * n
    P = [[Q(0)] * n for _ in range(n)]
    for order in permutations(range(n)):
        k, j = order[-1], order[-2]
        v = order[:-1]
        L = q[j][v[0]] - sum(q[k][h] for h in v[1:])
        L -= sum(q[i][h] for a, i in enumerate(v) for h in v[a+2:])
        U[k] = max(U[k], L)
        P[k][j] = max(P[k][j], L + q[v[-2]][k] - q[k][j])
    require(bounds(q) == bounds_dp(q) == (U, P), "peeling, DP and permutations disagree")


def rejected(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise AssertionError("invalid input accepted")


def large_checks():
    # Explicit full-support families: B * epsilon = 1/2 on every score.
    n = 64
    labels = Random(4067).sample(range(n), n)
    p, r = labels[-2:]
    h = tuple(labels[:-1])
    k = (*labels[:-2], r)
    shortcut = (labels[0], labels[-3], r)
    epsilon = Q(1, n * (n - 3))
    for pattern, up, ur, pair in [([(h, 1), (shortcut, 1)], 0, 0, Q(1, 2)),
                                   ([(h, 2), (k, 3)], Q(5, 2), Q(3, 2), Q(9, 2))]:
        q = flow(n, pattern)
        for i, j in permutations(range(n), 2):
            q[i][j] += epsilon
        check_peeling(q)
        result = solve(q)
        require(result["U"][p] == up and result["U"][r] == ur
                and sum(result["U"]) == up + ur, "large unary scores")
        require(result["P"][p][r] == result["M"] == pair, "large pair score")
    print("n=64: two dense rational families, exact scores and peeled flows OK.")


def main():
    rng = Random(17731)
    # 0->1 is the successor, 0->2 goes outside. Only the third choice
    # 0->4 is a chord; removing it exercises a non-tail deletion.
    chord = flow(6, [((0, 1, 3, 4, 5), 1), ((0, 2), 1), ((0, 4, 5), 1)])
    require(next(decompose(chord))[0] == (4, 5, 0), "missed third-neighbor chord")
    direct(chord)
    print("Third-neighbor chord, non-tail deletion and scoring invariants OK.")
    small = list(cycles(4))
    counts = 0
    for length in range(4):
        for multiset in combinations_with_replacement(small, length):
            direct(flow(4, [(v, 1) for v in multiset]))
            counts += 1
    print("n=4 multiset DP checks (up to 3 cycles):", counts)

    demo = example()
    one = solve(demo, "minima", True)
    require((one["M"], one["F"], one["D"]) == (Q(1, 2), Q(1, 4), Q(1, 2))
            and one["P"][3][4] == Q(1, 2) and not any(one["U"]), "default demo")
    fair = solve(demo, "fair", True)
    require(fair["feasible"] and max(fair["witness"]["X"]) == Q(1, 4), "fairness")
    custom = solve(demo, [0, 0, 0, "1/7", "1/8"], True)
    require(custom["D"] == Q(13, 56), "rational caps")
    require(verify(json.loads(json.dumps(custom, default=str))) == Q(13, 56), "JSON replay")
    star = flow(5, [((0, 1, 2, 3), 1), ((0, 4), 1), ((2, 4), 1)])
    star_result = solve(star, "fair", True)
    require(star_result["witness"]["X"] == [0, Q(1, 2), 0, Q(1, 2), Q(1, 2)], "star")
    zero = solve(flow(4, []), None, True)
    require(not zero["witness"]["cycles"] and zero["D"] == 0, "zero table")
    print("Exact LP checks: default, fair, fractional caps, star, zero; JSON replay OK")

    positive = checked = 0
    for n, trials in [(4, 24), (5, 32), (6, 10)]:
        for trial in range(trials):
            routes = [(tuple(rng.sample(range(n), n - 1)), Q(rng.randrange(1, 19), 2))]
            for _ in range(rng.randrange(1, 2 * n)):
                v = tuple(rng.sample(range(n), rng.randrange(2, n + 1)))
                routes.append((v, Q(rng.randrange(1, 9), rng.randrange(1, 6))))
            q = flow(n, routes)
            direct(q)
            caps = [Q(rng.randrange(5), 3) for _ in range(n)]
            budget = [None, "minima", "fair", caps][trial % 4]
            result = solve(q, budget, True)
            positive += result["D"] > 0
            checked += 1
    require(0 < positive < checked, "need both positive and zero overrun samples")
    print("n=4,5,6 seeded DP + exact LP checks:", checked, "positive D:", positive)
    for n in (7, 8, 9):
        for _ in range(5):
            routes = [(tuple(rng.sample(range(n), n - 1)), Q(7, 2))]
            routes += [(tuple(rng.sample(range(n), rng.randrange(2, n + 1))), Q(1, 3))
                       for _ in range(n)]
            table = flow(n, routes)
            check_peeling(table)
            require(bounds(table) == bounds_dp(table), "DP mismatch")
    print("n=7..9: 15 seeded peeling vs subset DP checks OK.")
    large_checks()

    invalid = deepcopy(demo)
    invalid[0][1] += 1
    rejected(parse, invalid)
    invalid[0][1] = 0.1
    rejected(parse, invalid)
    rejected(solve, demo, [0] * 4)
    rejected(solve, demo, [0, 0, -1, 0, 0])
    tampered = deepcopy(custom)
    tampered["witness"]["cycles"][0]["weight"] += 1
    rejected(verify, tampered)
    tampered = deepcopy(custom)
    tampered["witness"]["y"][0][1] += 100
    rejected(verify, tampered)
    print("Bad inputs and tampered primal/dual rejected; common.py OK")


if __name__ == "__main__":
    main()
