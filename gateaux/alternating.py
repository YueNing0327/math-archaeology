"""Exact certificate: an obstruction above .001 has at most ten sign runs.

Only the standard library and the earlier rational Gram helpers are used.
The trial JSON supplies integer denominator coefficients and regression
weights; neither the quality nor the provenance of that fit is assumed.
"""
from pathlib import Path
from fractions import Fraction as F
from math import comb, lcm
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from verify_correlation import require, positive_inverse
from verify_sample_count import M, T, ERR, gram, root, decimal

base=[(4,[(0,40)]),(5,[(0,60)]),(6,[(0,78)]),(6,[(47,128)]),(5,[(68,128)])]
bins=[(6,[(j,l),(60,68),(78,128)]) for j,l in [(40,41),(41,43),(43,45),(45,47)]]

D = 10**38
require(M == 128 and ERR * D < T)
GOAL = F(468099672, 10**12)
REST = F(540*3, 2*24*M**4)


def dot(a, b):
    require(len(a) == len(b))
    return sum(x*y for x, y in zip(a, b))


def powers(i, k):
    return [i**j for j in range(k)]


def fitted_numerator(k, nodes, q, weights):
    """Return the powers of t in P(t), integer coefficients in the grid basis.

    The denominator Q(t) is integer (scale already included). The regression
    fits Q(i) v_i; the final integer rounding defines P, not a source of error.
    """
    X = [powers(i, k) for i in nodes]
    A = [[F(sum(w*t[a]*t[b] for t, w in zip(X, weights)))
          for a in range(k)] for b in range(k)]
    inverse = positive_inverse(A)
    return [[round(w*dot(t, q)*dot(t, row)) for t, w in zip(X, weights)]
            for row in inverse]


def bernstein(i, k):
    """Rows converting powers in t into Bernstein coefficients on [i, i+1].

    Each row is scaled by the same positive integer."""
    d = k-1
    scale = lcm(*(comb(d, j) for j in range(k)))
    return [[sum(comb(a, b)*i**(a-b)*comb(j, b)*(scale//comb(d, b))
                 for b in range(min(a, j)+1)) for a in range(k)]
            for j in range(k)]


def cubic_rows(j):
    # Four equally spaced nodes numbered 0,...,3; interpolate on [j, j+1].
    # The middle controls are the endpoint values plus or minus derivative/3.
    middle = (((7, 18, -9, 2), (2, 21, -6, 1)),
              ((-2, 15, 6, -1), (-1, 6, 15, -2)),
              ((1, -6, 21, 2), (2, -9, 18, 7)))
    return [[18*int(h == j) for h in range(4)], *middle[j],
            [18*int(h == j+1) for h in range(4)]]


def certify(k, windows, proposal):
    trial_nodes = [i for l, r in windows for i in range(l, r+1)]
    q, w = proposal
    require(len(q) == k and len(w) == len(trial_nodes))
    require(all(type(c) == int for c in q+w) and min(w) >= 0)
    design = [i for i, wi in zip(trial_nodes, w) if wi > 0]
    P = fitted_numerator(k, design, q, [wi for wi in w if wi > 0])
    columns = list(zip(*P))
    cells = [i for l, r in windows for i in range(l, r)]
    centers = [max(0, min(M-3, i-1)) for i in cells]
    nodes = design + sorted({h for a in centers for h in range(a, a+4)} - set(design))
    ix = {t: j for j, t in enumerate(nodes)}
    G = [[gram(i, j)*D//T for j in nodes] for i in nodes]
    worst = F(0)
    count = 0
    for i, a in zip(cells, centers):
        rows = bernstein(i, k)
        Qc = [dot(row, q) for row in rows]
        require(min(Qc) > 0)
        Pc = [[dot(row, col) for col in columns] for row in rows]
        Vc = cubic_rows(i-a)
        for order in range(k+3):
            # Same positive scale for the coefficients of (Q*v_tilde - P, Q).
            u = [0]*len(nodes)
            den = 0
            for h in range(max(0, order-3), min(order, k-1)+1):
                j = order-h
                weight = comb(k-1, h)*comb(3, j)
                den += weight*18*Qc[h]
                for b, value in enumerate(Pc[h]):
                    u[b] -= 18*weight*value
                for b, value in enumerate(Vc[j]):
                    u[ix[a+b]] += weight*Qc[h]*value
            require(den > 0)
            active = [(b, x) for b, x in enumerate(u) if x != 0]
            num = sum(x*sum(G[b][c]*y for c, y in active) for b, x in active)
            upper = F(num+2*sum(map(abs, u))**2, D*den**2)
            worst = max(worst, upper)
            count += 1
    bound = root(worst) + REST
    print(k+1, windows, count, decimal(bound, True), flush=True)
    require(bound <= GOAL)
    return bound


def ten_points():
    """A single peel of norm <=0.000500 is impossible for this ten-tuple.
    A *pair* can nevertheless be peeled for total unit cost below .001.
    """
    from itertools import combinations
    positions = [0, 7, 23, 38, 54, 71, 89, 105, 121, 128]
    G = [[gram(i, j)*D//T for j in positions] for i in positions]
    signs = [(-1)**i for i in range(10)]
    threshold = F(547, 10**6)
    count = 0
    for J in combinations(range(10), 7):
        H = [[F(G[i][j] - (14 if i == j else 0), D)
              - signs[i]*signs[j]*threshold**2 for j in J] for i in J]
        positive_inverse(H)
        count += 1
    require(count == 120)
    print('Alternating ten-tuple:', positions)
    print('All', count, 'seven-subsets: fixed alternating signs, any probability norm >0.000547.')

    a = [120996633, 235257230, 235509266, 207440557, 130912418,
         57261124, 12622773, 0, 0, 0]
    b = [0, 0, 0, 22185556, 79451170, 143684539, 205392018, 225667952,
         215114067, 108504697]
    require(all(min(v) == 0 and sum(t > 0 for t in v) == 7 for v in [a, b]))

    def norm(v):
        u = [s*t for s, t in zip(signs, v)]
        num = dot(u, [dot(row, u) for row in G]) + 2*sum(v)**2
        return root(F(num, D))

    both = [x+y for x, y in zip(a, b)]
    paid = (norm(a)+norm(b)+norm(both))/sum(both)
    require(paid < F(844, 10**6))
    print('This same tuple, two groups jointly peeled, cost <=', decimal(paid, True))


def main():
    trial = json.loads((HERE/'alternating_windows.json').read_text(encoding='ascii'))
    require(len(trial) == len(base+bins))
    print('Alternating points, windows, controls, upper bound (incl. cubic remainder)')
    bounds = [certify(k, windows, row) for (k, windows), row in zip(base+bins, trial)]
    print('Maximum:', decimal(max(bounds), True))
    print('Certified: every alternating eleven-tuple contains a block')
    print('of <=7 with a signed probability sum of norm <=0.000468099672.')
    ten_points()


if __name__ == '__main__':
    main()
