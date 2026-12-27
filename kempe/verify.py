"""Independent finite checks for the return law and endpoint notes. Python 3.11+."""
from collections import defaultdict
from itertools import combinations, product
from math import comb
from random import Random

from solve import plan


def partitions(n):
    """All restricted growth strings of length n+1. Label 0 is fixed."""
    def visit(labels):
        if len(labels) == n+1:
            yield labels
        else:
            for label in range(max(labels)+2):
                yield from visit((*labels, label))
    yield from visit((0,))


def closure(rows, n):
    space = {(0,)*n}
    for row in rows:
        space.update({tuple((x+y) % 2 for x, y in zip(v, row)) for v in space})
    return space


def allowed(labels, k):
    # Do NOT augment k: project the frequency directly on all free flip signs.
    active = set()
    for i, x in enumerate(k, 1):
        if labels[i] and x % 2:
            active.symmetric_difference_update({labels[i]})
    return len(active) <= 1


def brute(targets, space):
    n = len(targets[0])

    def reset(labels, x):
        values = dict(zip(labels, (0, *x)))
        return all(values[b] == y for b, y in zip(labels, (0, *x)))

    return min((len(space)//sum(reset(p, x) for x in space), 2**(n-max(p)))
               for p in partitions(n) if all(allowed(p, k) for k in targets))


def check_recipe(result, space):
    # Work in twice-angle units, plus one independent half-turn bit per axis.
    # Each use of a pair is simulated as 2*m - (2*0 - value).
    n = len(next(iter(space)))
    axes = result["half_axes"]
    e = [[int(i == j) for j in range(1, n+1)] for i in range(n+1)]
    for row in result["recipes"]:
        value = e[row["start"]].copy()
        branch = [0]*len(axes)
        for i, j in row["add_pair"]:
            pos = axes.index((i, j))
            value = [a+b-(-t) for a, b, t in zip(e[i], e[j], value)]
            branch[pos] += 2
        for i, quantity in row["add_twice"]:
            value = [2*quantity*a+t for a, t in zip(e[i], value)]
        assert value == row["target"] and all(b % 2 == 0 for b in branch)
    flips = {tuple((w[i]+w[j]) % 2 for i, j in axes)
             for x in space for w in [(0, *x)]}
    assert len(flips) == result["min_return_states"]


def check_search():
    rng = Random(18760609)
    total = 0
    for n in range(1, 7):
        for _ in range(60):
            rows = [tuple(rng.randint(-8, 8) for _ in range(n))
                    for _ in range(rng.randint(1, 6))]
            loops = [tuple(rng.randint(-2, 2) for _ in range(n))
                     for _ in range(rng.randint(0, n+1))]
            result = plan(rows, loops)
            space = closure(loops, n)
            assert (result["min_return_states"], result["full_states_for_this_plan"]) == brute(rows, space)
            check_recipe(result, space)
            total += 1
    print("Search vs exhaustive partitions, recipes and reachable signs:", total)


def vector(n, i, j):
    return tuple(int(h == i) - int(h == j) for h in range(n))


def check_graph():
    count = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for chosen in product((0, 1), repeat=len(pairs)):
            edges = [pair for pair, keep in zip(pairs, chosen) if keep]
            rows = [vector(n, i, j) for i, j in edges] or [(0,)*n]
            cover = min(sum(v) for v in product((0, 1), repeat=n)
                        if all(v[i] or v[j] for i, j in edges))
            assert plan(rows)["min_return_states"] == 2**cover
            count += 1
    print("All labelled simple graphs with 1 to 5 vertices:", count)
    for lengths in ([1]*4, [3, 2, 5, 1, 4], [1, 8, 1, 8, 2, 4]):
        n = len(lengths)
        losses = []
        for budget in range(n):
            losses.append(min(
                sum(2*a*a*b*b for (i, a), (j, b) in combinations(enumerate(lengths), 2)
                    if not allowed(p, vector(n, i, j)))
                for p in partitions(n) if n-max(p) <= budget))
            assert losses[-1] == sum(2*(a*b)**2 for a, b in combinations(sorted(lengths)[:n-budget], 2))
        print("Squared length, amplitudes", lengths, "minimum MSE:", losses)


def expand(lengths, terms):
    """Integer Laurent expansion of sum c[p,q] z^p conjugate(z)^q."""
    n = len(lengths)
    total = defaultdict(int)
    for (p, q), c in terms.items():
        data = {(0,)*n: c}
        for step in [1]*p+[-1]*q:
            new = defaultdict(int)
            for k, coef in data.items():
                for i, a in enumerate(lengths):
                    new[(*k[:i], k[i]+step, *k[i+1:])] += coef*a
            data = new
        for k, coef in data.items():
            total[k] += coef
    return [k for k, coef in total.items() if coef] or [(0,)*n]


def check_endpoint():
    rng = Random(1874)
    total = 0
    # Real-valued polynomials, built symmetrically with integer coefficients.
    for n in (3, 4, 5):
        for a in ([1]*n, list(range(1, n+1))):
            for degree in range(1, 7):
                for q in range(degree//2+1):
                    p = degree-q
                    terms = {(p, q): 1, (q, p): 1, (0, 0): 5}
                    if degree > 2:
                        terms[(1, 0)] = terms[(0, 1)] = -7
                    rows = expand(a, terms)
                    # Only parity matters; keep one actual net frequency per class.
                    rows = list({tuple(t % 2 for t in k): k for k in rows}.values())
                    for generators in (list(product((0, 1), repeat=n)),
                                       [(1,)*n], [],
                                       *[[tuple(rng.randrange(2) for _ in a)
                                          for _ in range(m)] for m in range(1, n+1)]):
                        space = closure(generators, n)
                        r = len(space).bit_length()-1
                        d = r-int((1,)*n in space)
                        expected = 0 if degree == 1 else max(0, (d if degree % 2 else r)-1)
                        result = plan(rows, generators)
                        assert result["min_return_states"] == 2**expected
                        total += 1
    print("Endpoint classification, 3-5 arms, degrees 1-6:", total)
    # Equal-length nonradial exception 2H=(z^2+bar z^2)(4-s)(s-2).
    special = {(j+h, j+2-h): v for j, v in enumerate((-8, 6, -1)) for h in (0, 2)}
    assert plan(expand([1, 1], special))["min_return_states"] == 1
    assert plan(expand([2, 1], special))["min_return_states"] == 2
    for a, b in ((1, 1), (1, 2), (4, 3)):
        for power in range(1, 9):
            terms = {(j, j): comb(power, j)*(-a*a-b*b)**(power-j) for j in range(power+1)}
            assert plan(expand([a, b], terms))["min_return_states"] == 1+power%2
    print("Two-arm radial / nonradial cases:", 26)


def check_examples():
    for n in (3, 4, 5, 6):
        rows = [vector(n, 0, j) for j in range(1, n)]
        full, same = plan(rows), plan(rows, [(1,)*n])
        assert full["min_return_states"] == 2 and same["min_return_states"] == 1
        assert same["full_states_for_this_plan"] == 2**(n-1)
    signatures = [1, 2, 4, 3, 5, 6, 7]
    rows = [[(v >> i) & 1 for v in signatures] for i in range(3)]
    space = closure(rows, 7)
    assert plan([(1,)*7], rows)["min_return_states"] == 2
    assert all(plan([(1,)*7], [x, y])["min_return_states"] == 1
               for x, y in combinations(space, 2))
    print("Star trade-offs and seven-direction example: OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled; do not use -O.")
    check_search()
    check_graph()
    check_endpoint()
    check_examples()
