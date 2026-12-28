"""Ten alternating sites, lifted two-group windows, exact integer check."""
from pathlib import Path
from fractions import Fraction as F
from math import comb, lcm
import json
import sys

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE))
from verify_sample_count import M, T, ERR, gram, root, decimal
from verify_correlation import require, positive_inverse
from alternating import dot, bernstein, cubic_rows, REST

D = 10**38
require(M == 128 and ERR*D < T)
G = [[gram(i, j)*D//T for j in range(M+1)] for i in range(M+1)]
PWR = [bernstein(i, 7) for i in range(M)]
LABELS = [list(range(6))+[12], list(range(6, 12))+[12]]


def model(data):
    """Integer vector polynomials; the sixth power has the SAME coefficient."""
    require(len(data) == 2)
    Q, X, W, Y, labels = [], [], [], [], []
    for side, (q, weights) in enumerate(data):
        require(len(q) == 7 and all(type(j) == int for j in q))
        Q.append(q)
        for t, w in weights:
            require(type(t) == type(w) == int and 0 <= t <= M and w > 0)
            row = [0]*13
            for j, b in enumerate(LABELS[side]):
                row[b] = t**j
            X.append(row)
            W.append(w)
            Y.append(dot([t**j for j in range(7)], q))
            labels.append((side, t))
    columns = list(zip(*X))
    A = [[F(sum(w*u*v for w, u, v in zip(W, b, c))) for b in columns]
         for c in columns]
    inv = positive_inverse(A)
    scale = lcm(*(z.denominator for row in inv for z in row))
    P = []
    for row in inv:
        g = [int(z*scale) for z in row]
        P.append([round(F(w*y*dot(t, g), scale)) for t, w, y in zip(X, W, Y)])
    return Q, P, labels


def certify(windows, data):
    Q, P, labels = model(data)
    def gramrow(s, x):
        return [(1+int(s == t))*G[x][y] for t, y in labels]
    pg = [[[dot(row, c) for c in P] for row in
           (gramrow(s, i) for i in range(M+1))] for s in range(2)]
    pp = [[dot([pg[s][t][i] for s, t in labels], c) for c in P]
          for i in range(13)]
    worst = F(0)
    for side, ranges in enumerate(windows):
        use = LABELS[side]
        sizes = [sum(map(abs, P[i])) for i in use]+[1]*4
        cells = sorted({i for a, b in ranges for i in range(a, b)})
        require(cells and min(cells) >= 0 and max(cells) < M)
        gramP = [[pp[i][j] for j in use] for i in use]
        for i in cells:
            start = max(0, min(M-3, i-1))
            pgrid = [[pg[side][j][k] for k in use] for j in range(start, start+4)]
            g = [a+list(b) for a, b in zip(gramP, zip(*pgrid))]
            for j in range(start, start+4):
                g.append(pgrid[j-start]+[2*z for z in G[j][start:start+4]])
            rows = PWR[i]
            qc = [dot(a, Q[side]) for a in rows]
            require(min(qc) > 0)
            vc = cubic_rows(i-start)
            for k in range(10):
                h, den = [0]*11, 0
                for j in range(max(0,k-3), min(6,k)+1):
                    w = comb(6,j)*comb(3,k-j)
                    for a, u in enumerate(rows[j]):
                        h[a] -= 18*w*u
                    den += 18*w*qc[j]
                    for a, u in enumerate(vc[k-j]):
                        h[a+7] += w*qc[j]*u
                # At this order (numerator, denominator) have equal scale.
                # We never subdivide, so different orders need not share one.
                mag = dot(list(map(abs, h)), sizes)
                num = dot(h, [dot(h, row) for row in g])+4*mag**2
                worst = max(worst, F(num, D*den*den))
    return root(3*worst)+root(F(6))*REST


def main():
    data = json.loads((BASE/'paired_proposals.json').read_text(encoding='ascii'))
    pairs = [(a,a+45) for a in range(34,47)]
    require(len(data) == len(pairs))
    largest = F(0)
    for (a,d), trial in zip(pairs, data):
        top = certify([[(0,d)],[(a,128)]], trial)
        largest = max(largest,top)
        print('t4 >=', a, 't7 <=', d, 'paid <=', decimal(top, True), flush=True)
    require(largest <= F(964902999,10**12))
    print('Maximum:', decimal(largest,True))


if __name__ == '__main__':
    main()
