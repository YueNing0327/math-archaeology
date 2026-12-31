"""Finite checks for the two rotated Taylor windows. Standard library only."""
from itertools import combinations, permutations
import json

def window(t):
    slots = range(28)
    residues = range(7)
    missing = [k for k in slots if k*k - (2*t + 1)*k + t*t == 0]
    visible = [k for k in slots if k not in missing]
    weights = [sum(k % 7 == j for k in visible) for j in residues]
    # A Lagrange basis on any three selected nodes, each killing the other two.
    levels = min(sorted(sum(weights) - sum(weights[j] for j in nodes if j != i)
                        for i in nodes) for nodes in combinations(residues, 3))
    # Relax to every 6-by-6 matching, including those not projectively realizable.
    minimum = len(visible)**2
    cases = 0
    for left in combinations(residues, 6):
        a = [weights[j] for j in left]
        for right in permutations(residues, 6):
            b = [weights[j] for j in right]
            cost = sum(a)*sum(b)-sum(x*y for x, y in zip(a, b))
            minimum = min(minimum, cost)
            cases += 1
    # Attained by (X-z)(Y-z)(X-Y), z at a heaviest residue.
    omitted = weights.index(max(weights))
    actual = sum(1 for i in visible for j in visible
                 if len({i % 7, j % 7, omitted}) == 3)
    if (levels, cases, minimum) != ([18]*3, 35280, actual):
        raise ArithmeticError('matching check')
    return dict(t=t, missing=missing, counts=weights, thresholds=levels,
                matchings=cases, rank_two=actual)

def example():
    a,b = window(2), window(12)
    if (a['missing'],b['missing'],a['rank_two'],b['rank_two']) != ([1,4],[9,16],402,400):
        raise ArithmeticError('window mismatch')
    return dict(windows=[a,b], mixed_cost=min(a['rank_two'],b['rank_two'])*18**2)

if __name__ == '__main__':
    print(json.dumps(example(),indent=2))
