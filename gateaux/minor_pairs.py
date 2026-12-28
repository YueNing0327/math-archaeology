"""Pair-minor strict gap, round 18. Exact arithmetic throughout."""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_correlation import positive_inverse, require
from verify_secants import G, D, FULL
from rational_allocation import centred, bound


def pairs(gram, p, alpha, scan=False):
    n = len(p)
    I = range(n)
    require(n >= 4 and sum(p) == 1 and 0 < alpha**2 <= min(p) and alpha > 0)
    X = centred(gram, p)
    J = positive_inverse([[1+a for a in row] for row in X])
    J = [[J[i][j]/(p[i]*p[j])-1 for j in I] for i in I]
    costs = []
    for i, j in combinations(I, 2):
        wt = p[i]*p[j]
        c = wt*(J[i][i]+J[j][j]-2*J[i][j])
        d = wt*(J[i][i]*J[j][j]-J[i][j]**2)
        require(c > 0 and d > 0)
        costs.append((i, j, c, d))
    C = sum(e[2] for e in costs)
    E = sum(e[3] for e in costs)
    F = C/E
    require(F == bound(X, p, n-2)[0])
    short = min((C+s*alpha**2*c)/(E+s*alpha**2*d)
                for i, j, c, d in costs for s in (-1, 1))
    best = short
    if scan:
        # Scale the two arrays once, then use integer products.
        from math import lcm
        den = lcm(*(t.denominator for e in costs for t in e[2:]))
        tab = [(i, j, int(den*c), int(den*d)) for i, j, c, d in costs]

        weights = [alpha.denominator+s*alpha.numerator for s in (-1, 1)]
        best = min(Q(sum(c*r[i]*r[j] for i, j, c, d in tab),
                     sum(d*r[i]*r[j] for i, j, c, d in tab))
                   for r in product(weights, repeat=n))
    require(0 < best <= short <= F)
    # If t is the cost of one cheap bag, g^2 <= t tr(B^{-1}).
    H2 = [[sum(J[i][l]*p[l]*J[l][j] for l in I) for j in I] for i in I]
    require(C == sum(p[i]*J[i][i] for i in I))
    Binv = positive_inverse([
        [int(i == j)/p[i]-(C*J[i][j]-H2[i][j])/E for j in I] for i in I])
    trace = sum(Binv[i][i]/p[i] for i in I)-1
    require(trace > 0)
    def upper(t):
        diff = F-t
        limit = F-diff**2/(4*t*trace+2*diff)
        # Check F_0 < limit for these examples.
        positive_inverse([[int(i == j)*(C-1/limit)/p[i]-J[i][j] for j in I] for i in I])
        return limit
    return F, short, best, upper(short), upper(best)


def main():
    I = range(5)
    A = [[Q(3 if i == j else int((i-j) % 5 in (1, 4))) for j in I] for i in I]
    F, short, best, _, _ = pairs(A, [Q(1, 5)]*5, Q(2, 5), scan=True)
    require(F == Q(2, 7) and best <= short < F)
    print('5-cycle F:', F, 'pairs:', short, 'all 32 tilts:', best)
    p = [Q(v, 16) for v in (1, 2, 2, 2, 2, 2, 2, 2, 1)]

    A = [[Q((-1)**(i+j)*G[a][b]+18*(i == j), D)
          for j, b in enumerate(FULL)] for i, a in enumerate(FULL)]
    positive_inverse(A)
    vals = pairs(A, p, Q(1, 4), scan=True)
    require(vals[4] < vals[3] < vals[0])
    print('Nine anchors, upper Gram. Ceilings times 1e15:')
    for name, val in zip(('F', 'one bag (pairs)', 'one bag (512 tilts)',
                          'V (pairs)', 'V (512 tilts)'), vals):
        print(name, -(-val*10**15//1))


if __name__ == '__main__':
    main()
