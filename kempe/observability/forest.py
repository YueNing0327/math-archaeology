"""Exact forest-Gram design for freely chosen linear constraints (forest.md).

Usage, from the repository root:
  python -B kempe/observability/forest.py 2
  python -B kempe/observability/forest.py 2 --gram "[[2,-1,0],[-1,2,-1],[0,-1,2]]"
  python -B kempe/observability/forest.py 3 --file gram.json
  python -B kempe/observability/forest.py --check

Input: a JSON array of rows. Use integers or quoted rationals such as "2/3";
the Python API design(gram, k) also accepts Fraction. Floats are rejected.
Indices in the result are 1-based. The vector of weights includes zeroes.
For small problems only: enumerates up to binomial(m,k) candidate supports.
Rank-deficient inputs are allowed if rank >= k; zero rows are never selected.
This solves a free-design problem, not one with fixed measurement priors.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from json import loads
from pathlib import Path

if __package__:
    from .tree import inertia, rational
else:
    from tree import inertia, rational


# The first vector is 2 e_1 - 3 e_2 + 4 e_3; the others are the three basis vectors.
EXAMPLE = ((29, 2, -3, 4), (2, 1, 0, 0), (-3, 0, 1, 0), (4, 0, 0, 1))


@dataclass(frozen=True)
class ForestDesign:
    rank: int
    support: tuple[int, ...]        # 1-based reading indices, increasing
    weights: tuple[Fraction, ...]  # normalized, in original reading order
    cost: Fraction
    independent_supports: int
    optimal_supports: int           # counts only k-element supports

    @property
    def gamma_squared(self):
        return 1 / self.cost


def _rows(gram):
    if not isinstance(gram, (list, tuple)) or not gram:
        raise ValueError("Expected a nonempty matrix of rational entries")
    m = len(gram)
    if any(not isinstance(row, (tuple, list)) or len(row) != m for row in gram):
        raise ValueError("Expected a square matrix")
    try:
        g = tuple(tuple(rational(value) for value in row) for row in gram)
    except (ValueError, ZeroDivisionError) as error:
        raise ValueError("Use integers, Fraction or rational strings, not floats") from error
    if any(g[i][j] != g[j][i] for i, j in combinations(range(m), 2)):
        raise ValueError("Gram matrix must be symmetric")
    return g


def _parents(g):
    """Orient each component from a root. A visited nonparent neighbor closes a cycle."""
    parent, order = {}, []
    for root in range(len(g)):
        if root in parent:
            continue
        parent[root] = None
        queue = [root]
        while queue:
            i = queue.pop()
            order.append(i)
            for j, value in enumerate(g[i]):
                if i == j or j == parent[i] or not value:
                    continue
                if j in parent:
                    raise ValueError("Nonzero off-diagonal graph is not a forest")
                parent[j] = i
                queue.append(j)
    return parent, order


def _eliminate(g, parent, nodes):
    """LDL pivots and transformed RHS for G' w = 1, G' off-diagonal = -|G|.

    Nodes are in parent-before-child order. Induced subforests inherit it.
    A zero pivot with a remaining neighbor gives a negative 2x2 determinant;
    a zero pivot with no remaining neighbor is simply a null direction.
    """
    pivots = {i: g[i][i] for i in nodes}
    rhs = dict.fromkeys(nodes, Fraction(1))
    for i in reversed(nodes):
        j = parent[i]
        if pivots[i] < 0 or (not pivots[i] and j in pivots):
            raise ValueError("Gram matrix is not positive semidefinite")
        if j in pivots:
            edge = abs(g[i][j])
            multiplier = edge / pivots[i]
            pivots[j] -= edge * multiplier
            rhs[j] += rhs[i] * multiplier
    return pivots, rhs


def _solve(g, parent, nodes):
    pivots, rhs = _eliminate(g, parent, nodes)
    if not all(pivots.values()):
        return None
    budget = {}
    for i in nodes:
        j = parent[i]
        tail = abs(g[i][j]) * budget[j] if j in budget else 0
        budget[i] = (rhs[i] + tail) / pivots[i]
    return budget


def _verify(g, k, plan):
    """Independently verify attainment via exact inertia in original signs.

    The supported weighted Gram minus gamma^2 I is congruent to
    G_S - gamma^2 diag(1/p_i); it must be PSD with a nonzero kernel.
    This checks the achieved value, not optimality against arbitrary supports.
    """
    weights = plan.weights
    if min(weights) < 0 or sum(weights) != 1:
        raise AssertionError("Invalid normalized weights")
    support = [i for i, p in enumerate(weights) if p]
    if len(support) != k or tuple(i+1 for i in support) != plan.support:
        raise AssertionError("Invalid support")
    shifted = [[g[i][j] - (plan.gamma_squared/weights[i] if i == j else 0)
                for j in support] for i in support]
    negative, zero, _ = inertia(shifted)
    if negative or not zero:
        raise AssertionError("Response differs from claimed optimum")


def design(gram, k):
    """Return an optimum, breaking ties by the lexicographically first support.

    Exact forest test and PSD/rank validation before enumeration. Count only
    optimal k-supports: with dependent vectors there may also be other optima.
    Exponential worst case; each support solve uses O(k) arithmetic operations.
    """
    g = _rows(gram)
    if type(k) is not int or not 1 <= k <= len(g):
        raise ValueError("k must be an integer from 1 to the number of readings")
    parent, order = _parents(g)
    pivots, _ = _eliminate(g, parent, order)
    rank = sum(value > 0 for value in pivots.values())
    if k > rank:
        raise ValueError(f"Gram rank {rank} is below k={k}; no positive response")
    candidates = [i for i in order if g[i][i]]
    best = None
    count = ties = 0
    for nodes in combinations(candidates, k):
        budget = _solve(g, parent, nodes)
        if budget is None:
            continue
        count += 1
        cost = sum(budget.values())
        if best is not None and cost > best:
            continue
        support = tuple(sorted(i+1 for i in nodes))
        if cost == best:
            ties += 1
            if support >= selected:
                continue
        else:
            ties = 1
        best, selected, raw = cost, support, budget
    if best is None:
        raise AssertionError("PSD rank promised an independent support")
    weights = tuple(raw.get(i, Fraction(0))/best for i in range(len(g)))
    plan = ForestDesign(rank, selected, weights, best, count, ties)
    _verify(g, k, plan)
    return plan

def _check(condition, message):
    if not condition:
        raise AssertionError(message)


def _path_gram(mu, lengths):
    # Whiten the station norm. The difference rows are already perpendicular
    # to the fixed total-sum direction. Square roots cancel in inner products.
    rows = [[Fraction(int(t == i+1)-int(t == i), 1)/length
             for t in range(len(mu))] for i, length in enumerate(lengths)]
    return [[sum(u*v/m for u, v, m in zip(x, y, mu)) for y in rows] for x in rows]


def check():
    if __package__:
        from .chain import design as chain_design, verify as chain_verify
    else:
        from chain import design as chain_design, verify as chain_verify

    paths = unique = 0
    for n in range(2, 10):
        for seed in (0, 1, 2):
            mu = tuple(Fraction((i+1)*seed % 5+1, (i*seed) % 3+1) for i in range(n))
            lengths = tuple(Fraction((i+2)*seed % 7+1, (2*i*seed) % 5+1)
                            for i in range(n-1))
            g = _path_gram(mu, lengths)
            for k in range(1, n):
                plan = design(g, k)
                direct = chain_design(n, n-1-k, masses=mu, lengths=lengths)
                chain_verify(direct)
                _check(plan.gamma_squared == direct.gamma2, "Chain DP cost mismatch")
                if plan.optimal_supports == 1:
                    _check(plan.weights == direct.weights, "Unique chain budgets disagree")
                    unique += 1
                paths += 1
    print(f"PASS: {paths} weighted path comparisons with chain.py ({unique} unique)")

    # A genuinely branching Gram graph, mixed signs and a dependent center.
    plan = design(EXAMPLE, 2)
    _check((plan.rank, plan.support, plan.cost, plan.independent_supports,
            plan.optimal_supports) == (3, (1, 2), Fraction(34, 25), 6, 1),
           "Dependent star optimum")
    _check(plan.weights == (Fraction(3, 34), Fraction(31, 34), 0, 0), "Star weights")
    _check(design(EXAMPLE, 3).gamma_squared == Fraction(1, 3), "Star full rank")
    signs = (-1, 1, -1, 1)
    switched = [[v*signs[i]*signs[j] for j, v in enumerate(row)]
                for i, row in enumerate(EXAMPLE)]
    _check(design(switched, 2) == plan, "Sign switching changed the result")

    # Repeated, disconnected, zero and scaled readings. Some supports singular.
    disconnected = [[1, -1, 0, 0], [-1, 1, 0, 0], [0, 0, "1/4", 0], [0, 0, 0, 0]]
    repeated = design(disconnected, 2)
    _check((repeated.rank, repeated.independent_supports, repeated.optimal_supports,
            repeated.support, repeated.weights, repeated.gamma_squared) ==
           (2, 2, 2, (1, 3), (Fraction(1, 5), 0, Fraction(4, 5), 0), Fraction(1, 5)),
           "Disconnected tie or filtering error")
    print("PASS: dependent signed star, sign switching, singular supports and zero rows")
    bad = [
        ([], 1), ([[1, 0]], 1), ([[1, 0], [1, 1]], 1), ([[1, 2], [2, 1]], 1),
        ([[0, 1], [1, 0]], 1), ([[-1]], 1), ([[0]], 1), ([[1, 1], [1, 1]], 2),
        ([[3, 1, 1], [1, 3, 1], [1, 1, 3]], 2), ([[1]], True), ([[1]], 0),
        ([[1]], 2), ([[1.5]], 1), ([[True]], 1), ([["1/0"]], 1),
    ]
    for gram, k in bad:
        try:
            design(gram, k)
        except ValueError:
            continue
        raise AssertionError(f"Accepted invalid input: {gram}, k={k}")
    print(f"PASS: rejected {len(bad)} malformed or ineligible problems")


def main():
    parser = ArgumentParser(description="Exact scalar design for a forest Gram graph "
                            "(small problems: exhaustive support enumeration).")
    parser.add_argument("k", type=int, nargs="?", default=2,
                        help="retained dimension, default 2")
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--gram", help="JSON matrix, e.g. [[2,-1],[-1,2]]")
    source.add_argument("--file", type=Path, help="UTF-8 JSON matrix (quote fractions)")
    source.add_argument("--check", action="store_true", help="run self-tests")
    args = parser.parse_args()
    if args.check:
        check()
        return
    try:
        raw = args.file.read_text(encoding="utf-8-sig") if args.file else args.gram
        plan = design(loads(raw) if raw is not None else EXAMPLE, args.k)
    except (ValueError, OSError) as error:
        parser.error(str(error))
    print("Gram rank:", plan.rank)
    print("Support (1-based):", plan.support)
    print("Normalized weights:", ", ".join(map(str, plan.weights)))
    print("Cost =", plan.cost, " Gamma^2 =", plan.gamma_squared)
    print(f"Optimal / independent {args.k}-item supports: "
          f"{plan.optimal_supports} / {plan.independent_supports}")
    print("PASS: exact inertia at the reported threshold.")


if __name__ == "__main__":
    main()
