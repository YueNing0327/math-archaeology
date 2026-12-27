"""Exact finite certificates for double-star.md; Python 3.9+, standard library."""
from collections import Counter
from itertools import combinations, permutations
from math import factorial
from verify_star import add, cycle, require, score


def pair(i, j):
    return min(i, j), max(i, j)


def maxima(q, nodes):
    """Enumerate all L,J orientations, without assuming the shape of the support."""
    singles = Counter()
    pairs = Counter()
    for perm in permutations(nodes):
        k = perm[-1]
        edge = pair(k, perm[-2])
        left, both = score(q, perm[:-1], k)
        singles[k] = max(singles[k], left)
        pairs[edge] = max(pairs[edge], both)
    return {i: a for i, a in singles.items() if a}, {e: a for e, a in pairs.items() if a}


def rotate_to_end(h, i):
    start = h.index(i) + 1
    return h[start:] + h[:start]


def replacement(h, k, i):
    return cycle(k if j == i else j for j in h)


def short_cycles(m, k, i):
    # The second short cycle starts at k and goes directly to i+1.
    return cycle((k,) + tuple(range(1, i))), cycle((k,) + tuple(range(i + 1, m)))


def check_rotations(q, h, k):
    values = [score(q, h[j:] + h[:j], k) for j in range(len(h))]
    for j, (left, both) in enumerate(values):
        require(both == left + values[j-2][0] - values[j-1][0], ("rotation", h, j))


def check_side(h, k, weights):
    m = len(h)
    other = h[-1]
    h_other = h[:-1] + (k,)
    q = Counter()
    for i, u in weights.items():
        first, second = short_cycles(m, k, i)
        require((len(first), len(second)) == (i, m-i), "short lengths")
        lhs = cycle(h) + first + second
        rhs = cycle(h_other) + replacement(h, k, i)
        require(lhs == rhs, ("switch", h, k, i))
        add(q, lhs, u)
        require(score(first + second, h, k)[1] == 0, "center score on G")
        order = rotate_to_end(h, i)
        require(score(cycle(h_other), order, k)[1] == 0, "other center")
        for j in weights:
            require(score(replacement(h, k, j), order, k)[1] == int(i == j),
                    ("leaf cross-term", h, k, i, j))
            for component in short_cycles(m, other, j):
                require(score(component, order, k)[1] == 0,
                        ("short cross-term", h, k, i, j))
    # Include adjacent slots, even across the end; they cannot both be selected.
    for pos, i in enumerate(h):
        j = h[(pos+1) % m]
        order = rotate_to_end(h, i)
        first = replacement(h, k, i)
        second = replacement(h, k, j)
        long_cycle = cycle((k,) + order)
        short_cycle = cycle((k,) + order[1:-1])
        require(first + second == long_cycle + short_cycle, ("neighbor switch", h, k, i))
        require(score(second, order, k)[1] <= -1, ("neighbor penalty", h, k, i))
    return q


def check_curve(nodes, s, t, delta, a, b, pairs):
    """Check tight budgets, distinct slope changes and integral costs."""
    r = (len(nodes) - 1) // 2
    levels = sorted({0, delta} | set(a.values()) | {delta-y for y in b.values()})
    # With one shared leaf and no uniform floor, its two bends coincide.
    coincident = r == 2 and sum(a.values()) + sum(b.values()) == delta
    require(len(levels) == 2*r - int(coincident), "number of knots")
    require(len(pairs) == 2*r-1, "number of conflict edges")
    require(max(a.values(), default=0) + max(b.values(), default=0) <= delta, "middle")
    points = []
    for h in levels:
        x = {i: max(0, a.get(i, 0)-h) + max(0, b.get(i, 0)-delta+h)
             for i in nodes}
        x[s], x[t] = h, delta-h
        require(all(type(v) is int and v >= 0 for v in x.values()), "integer costs")
        tight = set()
        for i, j in combinations(nodes, 2):
            bound = pairs.get((i, j), 0)
            require(x[i] + x[j] >= bound, ("feasibility", i, j))
            if x[i] + x[j] == bound:
                tight.update((i, j))
        require(all(not x[i] or i in tight for i in nodes), "minimality")
        points.append(x)
    for prev, mid, nxt in zip(points, points[1:], points[2:]):
        require(any((mid[i]-prev[i])*(nxt[s]-mid[s]) != (nxt[i]-mid[i])*(mid[s]-prev[s])
                    for i in nodes), "redundant bend")
    return len(points)


def main():
    orientations = knots = 0
    for m in range(3, 13):
        n = m+1
        s, t = m, m+1
        nodes = tuple(range(1, n+1))
        hs = tuple(range(1, m)) + (t,)
        ht = hs[:-1] + (s,)
        active = tuple(range(2, 2*(m//2), 2))
        u, v = {i: i for i in active}, {i: i+1 for i in active}
        base = check_side(hs, s, u) + check_side(ht, t, v)
        total = sum(u.values()) + sum(v.values())
        if m == 3:
            base = cycle((1, 2, 3)) + cycle((1, 4)) + cycle((2, 4))
            require(base == cycle((1, 2, 4)) + cycle((1, 4, 2, 3)), "four vertices")
            total = 1

        # Scale by 2D so that adding 1 to all edges equals delta=1/2 unscaled.
        D = n*(n-3)//2
        for scale, floor in ((1, 0), (2*D, 1)):
            q = Counter()
            add(q, base, scale)
            if floor:
                q.update(permutations(nodes, 2))
            require(all(q[i, j] >= floor for i, j in permutations(nodes, 2)), "floor")
            delta = scale*total - floor*D
            a = {i: scale*x - floor*D for i, x in u.items()}
            b = {i: scale*x - floor*D for i, x in v.items()}
            pairs = {(s, t): delta}
            for h, k, weights in ((hs, s, a), (ht, t, b)):
                check_rotations(q, h, k)
                require(score(q, h, k)[1] == delta, ("center", m, floor))
                for i, x in weights.items():
                    require(score(q, rotate_to_end(h, i), k)[1] == x, "leaf")
                    pairs[pair(i, k)] = x
            if n <= 8:
                require(maxima(q, nodes) == ({}, pairs), ("all orientations", m, floor))
                orientations += factorial(n)
            knots += check_curve(nodes, s, t, delta, a, b, pairs)
    print("PASS: n=4..13, sparse and positive integer examples; both centers,")
    print("      every switch, neighbor penalty, cross-term and rotation;")
    print(f"      {orientations} orientations (n<=8); {knots} integral Pareto knots.")


if __name__ == "__main__":
    main()
