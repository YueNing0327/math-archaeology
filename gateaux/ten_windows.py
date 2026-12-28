"""Seven endpoint or gap windows for two-group peeling of alternating ten-tuples.

This verifier uses the three-root enclosure of the companion 九反 work.
The left and right caps differ: a common positive normalization is essential.
Only Python 3.10+, integer and rational arithmetic; no numerical optimizer.
"""
import json
import sys
from fractions import Fraction as Q
from itertools import product, combinations
from math import comb, isqrt, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from alternating import (M, D, T, ERR, gram, REST, dot, decimal, require,
                        bernstein, fitted_numerator, cubic_rows)
from outer_panels import mul, add, cheb

CASES = [
    ((18,18,33),(18,18,35), [(4,128)]),
    ((18,18,33),(18,18,35), [(0,124)]),
    ((4,18,33),(4,18,35), [(0,4),(15,128)]),
    ((4,18,33),(4,18,35), [(0,113),(124,128)]),
    ((4,15,33),(4,15,35), [(0,15),(32,128)]),
    ((4,15,33),(4,15,35), [(0,96),(113,128)]),
    ((4,15,32),(4,15,32), [(0,128)]),
]

UNIT = 10**12
require(M == 128 and ERR*D < T)
G = [[gram(i, j)*D//T for j in range(M+1)] for i in range(M+1)]
CELLS = [bernstein(i, 9) for i in range(M)]
TERMS = [[(j,k-j,comb(8,j)*comb(3,k-j))
          for j in range(max(0,k-3), min(8,k)+1)] for k in range(12)]


def corners(caps, reverse):
    """Enclose all root choices by a rational simplex of four polynomials."""
    require(len(caps) == 3 and 0 < caps[0] <= caps[1] <= caps[2] < M)
    roots = [Q(a, M-a) for a in caps]
    def coeff(values):
        return [sum(prod(t) for t in combinations(values,k)) for k in range(4)]
    vertices = [coeff([0]*(3-j)+roots[3-j:]) for j in range(4)]
    for endpoint in product(*[(0,x) for x in roots]):
        v = coeff(endpoint)
        for k in range(3,-1,-1):
            mass = v[k]/vertices[k][k]
            require(mass >= 0)
            v = [a-mass*b for a,b in zip(v,vertices[k])]
        require(not any(v))
    t, u = ([128,-1], [0,1]) if reverse else ([0,1], [128,-1])
    polys = []
    for k in range(4):
        poly = [1]
        for i, cap in enumerate(caps):
            factor = mul([M-cap], t)
            if i >= 3-k:
                factor = add(factor, mul([-cap], u))
            poly = mul(poly,factor)
        polys.append(poly)
    return polys, prod(M-a for a in caps)


def errors(q, w, nodes, cells):
    """Controls of (q*v_tilde - P, q) with a squared-error numerator."""
    require(len(q) == 9 and len(w) == len(nodes))
    require(all(type(h) == int and h > 0 for h in w))
    P = fitted_numerator(9, nodes, q, w)
    inner = [[dot(c, [row[j] for j in nodes]) for c in P] for row in G]
    B = [[dot(c, [inner[j][a] for j in nodes]) for c in P] for a in range(9)]
    magnitudes = [sum(map(abs,c)) for c in P]+[1]*4
    for i in cells:
        start = max(0, min(125, i-1))
        gramrows = [a+list(b) for a,b in zip(B, zip(*inner[start:start+4]))]
        for j in range(start,start+4):
            gramrows.append(inner[j]+G[j][start:start+4])
        pc = CELLS[i]
        qc = [dot(c,q) for c in pc]
        vc = cubic_rows(i-start)
        for terms in TERMS:
            u, den = [0]*13, 0
            for j,k,w0 in terms:
                den += 18*w0*qc[j]
                for a,b in enumerate(pc[j]):
                    u[a] -= 18*w0*b
                for a,b in enumerate(vc[k]):
                    u[a+9] += w0*qc[j]*b
            m = dot(magnitudes,list(map(abs,u)))
            sq = sum(x*sum(v*y for v,y in zip(row,u)) for x,row in zip(u,gramrows))
            yield den, sq+2*m*m


def verify(case, proposal):
    lcap, rcap, intervals = case
    nodes, profile, weights = proposal
    require(len(set(nodes)) == len(nodes) and all(type(i) == int and 0<=i<=M for i in nodes))
    require(len(profile) == 8 and len(weights) == 3 and all(len(w)==16 for w in weights))
    cells = [i for a,b in intervals for i in range(a,b)]
    require(min(cells) >= 0 and max(cells) < M)
    L, sl = corners(lcap,False)
    R, sr = corners(rcap,True)
    trial = [cheb(c) for c in profile]
    require(all(min(dot(row,c) for i in cells for row in bernstein(i,6)) > 0 for c in trial))
    worst = 0
    count = 0
    for k,(i,j) in enumerate(product(range(4),repeat=2)):
        A = [sl*x for x in mul(R[j],trial[i])]
        B = [sr*x for x in mul(L[i],trial[4+j])]
        C = add(A,B)
        streams = [errors(q,w[k],nodes,cells) for q,w in zip((A,B,C),weights)]
        for triple in zip(*streams,strict=True):
            den = triple[2][0]
            require(den > 0 and den == triple[0][0]+triple[1][0])
            cost = sum(isqrt((UNIT**2*sq)//(D*den**2))+1 for _,sq in triple)
            rest = sum(abs(c) for c,_ in triple)*UNIT*REST.numerator//(REST.denominator*den)+1
            worst = max(worst,cost+rest)
            count += 1
    require(count == 16*12*len(cells))
    print(lcap, rcap, intervals, count, decimal(Q(worst,UNIT), True), flush=True)
    return worst, count


def main():
    proposals = json.loads((HERE/'ten_windows.json').read_text(encoding='ascii'))
    require(len(proposals) == len(CASES))
    results = [verify(case,proposal) for case,proposal in zip(CASES,proposals)]
    worst = max(r for r,_ in results)
    require(Q(worst,UNIT) <= Q(979313566,10**12))
    print('Window triples:',sum(c for _,c in results),'maximum:',decimal(Q(worst,UNIT),True))


if __name__ == '__main__':
    main()
