"""Gateaux unit model: at most two sign changes, orthogonal variance bound.

This certificate uses exact integers and rational numbers. The JSON contains
trial denominators and weights only. It need not be a converged minimax fit.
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
from alternating import bernstein, cubic_rows, fitted_numerator, dot, REST

D = 10**38
B = 10**15
GOAL = F(96, 10**5)
RATE = F(1, 5)
require(M == 128 and ERR*D < T)
GRID = [[gram(i, j)*D//T for j in range(M+1)] for i in range(M+1)]


def separator():
    anchors = [round(F(i*M, 20)) for i in range(21)]
    gram21 = [[GRID[i][j] for j in anchors] for i in anchors]
    inv = positive_inverse([[F(g, D) for g in row] for row in gram21])
    X = [F(i, M)-F(1, 2) for i in range(M+1)]
    coeff = [[round(B*dot(row, [X[i]**a for i in anchors])) for row in inv]
             for a in range(3)]
    def norm2(c):
        v = dot(c, [dot(row, c) for row in gram21])
        return F(v+2*sum(map(abs, c))**2, B*B*D)

    bounds = [F(1), F(8, 5), F(3)]
    seconds = [F(6, 100), F(9, 100), F(18, 100)]
    for a, c in enumerate(coeff):
        unit = B*D
        require(all((unit*z**a).denominator == 1 for z in X))
        y = [dot(c, [row[j] for j in anchors])-int(unit*z**a)
             for row, z in zip(GRID, X)]
        err = 2*sum(map(abs, c))
        d1 = [(t-s)*M for s, t in zip(y, y[1:])]
        d2 = [(t-s)*M for s, t in zip(d1, d1[1:])]
        # Linear extrapolation to the two boundary nodes.
        d2 = [2*d2[0]-d2[1], *d2, 2*d2[-1]-d2[-2]]
        top0 = F(max(map(abs, y))+err, unit)
        top1 = F(max(map(abs, d1))+2*M*err, unit)
        top2 = F(max(map(abs, d2))+12*M*M*err, unit)
        continuous2 = top2+F(5*540, 4*M*M)*bounds[a]
        continuous1 = top1+seconds[a]/(2*M)
        continuous0 = top0+seconds[a]/(8*M*M)
        require(norm2(c) <= bounds[a]**2 and continuous2 <= seconds[a])
        require(continuous1 < F(2, 1000) and continuous0 < F(1, 50000))
        print('power', a, 'norm, |R|, |R\'|, |R\'\'| <=',
              *(decimal(t, True) for t in [root(norm2(c)), continuous0,
                                          continuous1, continuous2]))

    # Secant slope/intercept: the absolute error per column is <= 0.002.
    eta = F(2, 1000)
    require(eta/2+F(1, 50000) < eta)
    amp = (1+eta)/(1-2*eta)
    amax, bmax = F(102, 100), F(27, 100)
    require(amp <= amax and F(1, 4)+eta+2*eta*amp <= bmax)
    def corner(a, b):
        return norm2([v2-a*v1-b*v0 for v0, v1, v2 in zip(*coeff)])

    normmax = max(corner(a, b) for a in (-amax, amax) for b in (-bmax, bmax))
    lower2 = 2-seconds[2]-amax*seconds[1]-bmax*seconds[0]
    require(normmax <= F(42, 10)**2 and lower2 >= 2*RATE*F(42, 10))
    print('separating vector norm <=', decimal(root(normmax), True),
          'second derivative >=', decimal(lower2), 'rate >=', decimal(RATE))


def partition(rows):
    # Joint controls of a vector and its positive denominator. De Casteljau.
    n = len(rows)-1
    left, right = [], []
    for j in range(n+1):
        left.append([x << (n-j) for x in rows[0]])
        right.append([x << (n-j) for x in rows[-1]])
        rows = [[x+y for x, y in zip(a, b)] for a, b in zip(rows, rows[1:])]
    return left, right[::-1]


DEGREE = 5
ELEVATION = lcm(*(comb(8, j) for j in range(9)))
POWER_ROWS = [bernstein(i, DEGREE+1) for i in range(M)]
SAFE = F(999, 1000)
require(REST <= (1-SAFE)*GOAL)


def window(r, s, proposal):
    q, design = proposal
    nodes = [j for j, w in design]
    weights = [w for j, w in design]
    require(len(q) == DEGREE+1 and len(set(nodes)) == len(nodes))
    require(all(type(a) == int for a in q+nodes+weights))
    require(min(nodes) >= 0 and max(nodes) <= M and min(weights) > 0)
    P = fitted_numerator(DEGREE+1, nodes, q, weights)
    # Basis in a cell = six numerator vectors and its four grid vectors.
    pg = [[dot([row[j] for j in nodes], c) for c in P] for row in GRID]
    pp = [[dot([pg[j][a] for j in nodes], c) for c in P] for a in range(6)]
    magnitudes = [sum(map(abs, c)) for c in P]+[1]*4

    def inspect(rows, z, scale, G):
        # Segment [z,z+1] divided by scale in grid coordinates.
        distance = lambda i: max(0, i*scale-z-1, z-(i+8)*scale)
        weight = GOAL**2+2*GOAL*RATE*F(distance(r)*distance(s), (scale*M)**2)
        limit = weight*SAFE**2*D
        for row in rows:
            h, den = row[:-1], row[-1]
            require(den > 0)
            num = dot(h, [sum(t*u for t, u in zip(v, h)) for v in G])
            num += 2*dot(list(map(abs, h)), magnitudes)**2
            if num*limit.denominator > den*den*limit.numerator:
                require(scale < 128)
                return max(inspect(half, 2*z+a, 2*scale, G)
                           for a, half in enumerate(partition(rows)))
        return scale

    deepest = 1
    for i, monomials in enumerate(POWER_ROWS):
        Qc = [dot(row, q) for row in monomials]
        require(min(Qc) > 0)
        start = max(0, min(M-3, i-1))
        Vc = cubic_rows(i-start)
        sub = pg[start:start+4]
        G = [a+list(b) for a, b in zip(pp, zip(*sub))]
        G += [pg[j]+GRID[j][start:start+4] for j in range(start, start+4)]
        rows = []
        for order in range(9):
            h = [0]*11
            for j in range(max(0, order-3), min(order, 5)+1):
                l = order-j
                weight = comb(5, j)*comb(3, l)
                for b, value in enumerate(monomials[j]):
                    h[b] -= weight*18*value
                for b, value in enumerate(Vc[l]):
                    h[6+b] += weight*value*Qc[j]
                h[-1] += weight*18*Qc[j]
            # One common scale is essential before de Casteljau subdivision.
            factor = ELEVATION//comb(8, order)
            rows.append([factor*x for x in h])
        deepest = max(deepest, inspect(rows, i, 1, G))
    return deepest


def main():
    separator()
    windows = [(r, s) for r in range(0, M, 8) for s in range(r, M, 8)]
    trial = json.loads((HERE/'two_changes.json').read_text(encoding='ascii'))
    require(len(windows) == len(trial) == 136)
    by_depth = {}
    for (r, s), proposal in zip(windows, trial):
        scale = window(r, s, proposal)
        by_depth[scale] = by_depth.get(scale, 0)+1
    print('Root-cell pairs by deepest dyadic scale:', sorted(by_depth.items()))
    print('Certified: all 136 pairs on [1,2]; <=2 sign changes, gap <=',
          decimal(GOAL, True))


if __name__ == '__main__':
    main()
