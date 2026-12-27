"""Finite checks for inverse.md; Python 3.10+, standard library only.

Use integer-scaled edges and the original permutation sums, without a
transport solver, subset DP, or the rotation recurrence for scoring.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import lcm
from random import Random


def require(test, context):
    if not test:
        raise ArithmeticError(context)


def placement_possible(m, left, right, common):
    limit = m // 2 - 1
    return (max(left, right) <= limit
            and not (m % 2 == 0 and left == right == limit and common < limit))


def positions(m, left, right, common):
    """Zero-based common path, so the first allowed position is 1."""
    if left < right:
        second, first = positions(m, right, left, common)
        return first, second
    first = tuple(range(1, 2 * left, 2))
    second = first[:common] + tuple(range(2 * common + 2, 2 * right + 1, 2))
    require(all(1 <= i < m - 2 for i in first + second), "position overflow")
    require((len(first), len(second), len(set(first) & set(second))) ==
            (left, right, common), "wrong overlap")
    for group in first, second:
        require(all(j - i >= 2 for i, j in zip(group, group[1:])), "adjacency")
    return first, second


def test_positions():
    count = 0
    for m in range(3, 16):
        masks = [v for v in range(1 << (m - 3)) if not (v & (v << 1))]
        feasible = {(x.bit_count(), y.bit_count(), (x & y).bit_count())
                    for x, y in product(masks, repeat=2)}
        for left, right in product(range(m), repeat=2):
            for common in range(min(left, right) + 1):
                triple = left, right, common
                valid = placement_possible(m, *triple)
                require(valid == (triple in feasible), ("position criterion", m, triple))
                if valid:
                    positions(m, *triple)
                count += 1
    return count


def add(q, cycle, weight):
    require(weight >= 0 and len(cycle) == len(set(cycle)) >= 2, ("bad cycle", cycle))
    for i, j in zip(cycle, cycle[1:] + cycle[:1]):
        q[i][j] += weight


def base(n, eta):
    return [[eta if i != j else F(0) for j in range(n)] for i in range(n)]


def construct(n, us, ut, a, b, delta, e):
    """Equations (4),(5) and the uniform floor. Returned indices are 0-based."""
    p = n - 2
    s, t = p, p + 1
    eta = e / (n * (n - 3) // 2)
    q = base(n, eta)
    if not (us or a) and (ut or b):
        us, ut, a, b, s, t = ut, us, b, a, t, s
    core = tuple(range(p))
    hs, ht = core + (t,), core + (s,)
    two = bool(ut or b)
    add(q, hs, us + e)
    add(q, ht, ut + e if two else F(0))
    for group, main, label in [(a, hs, s), (b, ht, t)]:
        for i, weight in group.items():
            add(q, main[:i] + (label,) + main[i + 1:], weight)
    if two:
        add(q, ht, sum(a.values()))
        add(q, hs, sum(b.values()))
        rest = delta - e - sum(a.values()) - sum(b.values())
    else:
        maximum = max(a.values(), default=0)
        add(q, ht, maximum)
        rest = delta - maximum
    add(q, hs, rest)
    if n == 4:
        add(q, (p - 1, s), rest)
        add(q, (s, 0), rest)
    else:
        add(q, (p - 1, s, 0), rest)
    return q


def scores(table):
    n = len(table)
    scale = lcm(*(v.denominator for row in table for v in row))
    q = [[int(x * scale) for x in row] for row in table]
    for i, row in enumerate(q):
        require(min(row) >= 0 and row[i] == 0 and sum(row) == sum(r[i] for r in q),
                ("unbalanced", table, i))
    unary = [0] * n
    pairs = [[0] * n for _ in range(n)]
    winner, score = None, 0
    skips = [(i, j) for i in range(n - 1) for j in range(i + 2, n - 1)]
    for w in permutations(range(n)):
        s, t = w[-1], w[-2]
        value = q[t][w[0]] - sum(q[w[i]][w[j]] for i, j in skips)
        value -= sum(q[s][j] for j in w[1:-1])
        joint = value + q[w[-3]][s] - q[s][t]
        if value > unary[s]:
            unary[s] = value
        if joint > pairs[s][t]:
            pairs[s][t] = joint
        if joint > score:
            winner, score = w, joint
    require(all(pairs[i][j] == pairs[j][i] for i, j in combinations(range(n), 2)),
            "pair symmetry")
    u = [F(x, scale) for x in unary]
    pair = [[F(x, scale) for x in row] for row in pairs]
    total = max(F(score, scale), max(u))
    excess = {(i, j): pair[i][j] - u[i] - u[j]
              for i, j in combinations(range(n), 2) if pair[i][j] > u[i] + u[j]}
    return u, total, excess, winner


def test_forward(q, observed):
    """Check necessity on the actual maximizing order, even in a tie."""
    u, total, excess, winner = observed
    n = len(q)
    eta = min(q[i][j] for i, j in permutations(range(n), 2))
    delta = total - sum(u)
    require(delta >= 0 and sum(x > 0 for x in u) <= 2, ("delta", observed))
    if not delta:
        require(not excess and not (eta and sum(x > 0 for x in u) == 2), "point case")
        return 0
    core = winner[:-2]
    t, s = winner[-2:]
    require(all(u[i] == 0 for i in core), "outer unary")
    require(excess[tuple(sorted((s, t)))] == delta, ("principal", winner))
    require(all({i, j} & {s, t} for i, j in excess), "outer conflict")
    e = eta * (n * (n - 3) // 2)
    active = 0
    cost = F()
    balance = sum(q[i][j] for k, i in enumerate(core) for j in core[k + 2:])
    maxima = F()
    for a, b in [(s, t), (t, s)]:
        leaves = [excess.get(tuple(sorted((i, a))), 0) for i in core]
        require(not (leaves[0] or leaves[-1]) and
                not any(x and y for x, y in zip(leaves, leaves[1:])), "spacing")
        gamma = u[a] - total + q[core[-1]][a] - q[a][b]
        out = sum(q[a][i] for i in core[1:])
        balance += out - gamma
        maxima += max(leaves)
        cost += sum(leaves)
        if u[a] or any(leaves):
            active += 1
            require(out >= gamma + sum(leaves) + (len(core) - 1) * eta, "one side")
    require(balance == delta and maxima <= delta, ("identity", observed))
    if active == 2:
        require(cost + e <= delta, ("two-sided bound", observed))
    return 1


def test_constructions():
    count = two_sided = boundary = 0
    for n in range(4, 10):
        m = n - 1
        limit = m // 2 - 1
        choices = [(i, j, k) for i, j in product(range(limit + 1), repeat=2)
                   for k in range(min(i, j) + 1) if placement_possible(m, i, j, k)]
        settings = list(product([F(0), F(3, 7)], [F(0), F(5, 4)], range(3)))
        if n == 8:
            settings = [(F(0), F(0), 1), (F(3, 7), F(0), 2)]
        if n == 9:
            choices = [(3, 3, 3), (3, 2, 0), (0, 3, 0)]
            settings = [(F(0), F(0), 1)]
        for triple in choices:
            first, second = positions(m, *triple)
            a = {v: F(2 * i + 3, 5) for i, v in enumerate(first)}
            b = {v: F(i + 1, 3) for i, v in enumerate(second)}
            for us, ut, mode in settings:
                two = (us or a) and (ut or b)
                if two:
                    e = [F(0), F(4, 9), F(1, 2)][mode]
                    delta = sum(a.values()) + sum(b.values()) + e + (mode == 2)
                    two_sided += 1
                else:
                    e = [F(0), F(53, 3), F(3, 2)][mode]
                    delta = max([F(0)] + list(a.values()) + list(b.values())) + (mode == 2)
                q = construct(n, us, ut, a, b, delta, e)
                observed = scores(q)
                test_forward(q, observed)
                s, t = n - 2, n - 1
                target = {(s, t): delta} if delta else {}
                target.update({(i, s): x for i, x in a.items()})
                target.update({(i, t): x for i, x in b.items()})
                expected = ([F(0)] * (n - 2) + [us, ut], us + ut + delta, target)
                require(observed[:3] == expected, (n, triple, mode, observed, expected))
                if two and mode == 1:
                    actual = min(q[i][j] for i, j in permutations(range(n), 2))
                    require(actual * (n * (n - 3) // 2) == e, "floor equality")
                    boundary += 1
                count += 1
    print("PASS inverse:", count, "exact reconstructions;", two_sided,
          "both sides active;", boundary, "positive floor equalities")


def test_other_flows():
    rng = Random(81864)
    count = positive = 0
    for n in range(4, 8):
        for case in range(48):
            q = base(n, F(case % 3, 11))
            order = tuple(rng.sample(range(n), n))
            first = order[:-1]
            second = order[:-2] + (order[-1],)
            add(q, first, rng.randrange(1, 10))
            add(q, second, rng.randrange(1, 10))
            for _ in range(rng.randrange(8)):
                cycle = tuple(rng.sample(range(n), rng.randrange(2, n + 1)))
                add(q, cycle, F(rng.randrange(1, 8), 3))
            positive += test_forward(q, scores(q))
            count += 1
    print("PASS forward:", count, "independent mixtures;", positive, "positive conflicts")


if __name__ == "__main__":
    print("PASS position criterion:", test_positions(), "cardinality triples")
    test_constructions()
    test_other_flows()
