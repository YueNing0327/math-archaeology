"""Exact signed-tangent certificate for nine alternating runs on continuous boxes.
Python 3.10+ and the earlier rational helpers in this directory.
"""
from pathlib import Path
import sys
import json
from itertools import product
from math import comb, lcm, prod
from fractions import Fraction as F

HOME = Path(__file__).resolve().parent
sys.path.insert(0, str(HOME))
from alternating import (M, D, T, ERR, gram, require, decimal, REST, root,
                        positive_inverse, dot, cubic_rows, bernstein)
from outer_panels import add, mul
from eight_nine_panels import fitted

BOXES = [(0,1), (7,9), (24,26), (43,45), (62,64),
         (82,84), (102,104), (119,121), (127,128)]
SPACES = [
    (124145, [0,8,44,63,83,120]),
    (1364751, [0,8,44,63,103,120]),
    (946930, [0,8,44,63,103,127]),
    (117563, [0,25,44,63,103,127]),
    (3192786, [0,25,44,83,103,127]),
    (201757, [0,25,63,83,103,127]),
    (1662243, [0,25,63,83,120,127]),
    (1130047, [8,25,63,83,120,127]),
    (1259778, [8,44,63,83,120,127])]
TARGET = F(1,1000)
BMAX = F(28,10000)
COS = F(192,1000)
ANGLES = [COS, F(174,1000)]
UNIT = 10**15
require(M == 128 and D == 10**38 and ERR*D < T)
GRID = [[gram(i,j)*D//T for j in range(M+1)] for i in range(M+1)]
NODES = [t for a,b in BOXES for t in range(a,b+1)]
CELLS = [(t,(-1)**k) for k,(a,b) in enumerate(BOXES) for t in range(a,b)]
ELEVATE = lcm(*(comb(11,j) for j in range(12)))


def power_basis(c):
    """Integer polynomial 64^6 sum c_j T_j(t/64-1)."""
    require(len(c) == 7 and all(type(x) == int for x in c))
    T0 = [[1], [-64,1]]
    for i in range(2,7):
        T0.append(add(mul([-128,2], T0[-1]), [-4096*x for x in T0[-2]]))
    p = [0]*7
    for j,a in enumerate(c):
        p = add(p,[a*64**(6-j)*b for b in T0[j]])
    require(all(dot(row,p) > 0 for i,_ in CELLS for row in bernstein(i,7)))
    return p


def grid_control(i,row):
    a = max(0,min(M-3,i-1))
    return [(a+j,c) for j,c in enumerate(row)]


def mixed_projection():
    """A convex combination of rank-six residual lengths."""
    terms = []
    for w, anchors in SPACES:
        require(w>0 and len(anchors)==6)
        inv = positive_inverse([[F(GRID[i][j]) for j in anchors] for i in anchors])
        terms.append((w, anchors, inv))
    bound = F(0)
    scale = sum(w for w,_,_ in terms)
    for i,_ in CELLS:
        a = max(0,min(M-3,i-1))
        for row in cubic_rows(i-a):
            x = grid_control(i,row)
            cost = F(0)
            for w,anchors,inv in terms:
                g = [sum(z*GRID[j][h] for j,z in x) for h in anchors]
                c = [round(UNIT*dot(r,g)) for r in inv]
                u = [(j,z*UNIT) for j,z in x] + list(zip(anchors,[-v for v in c]))
                sq = sum(b*c1*GRID[j][k] for j,b in u for k,c1 in u)
                sq += 2*sum(abs(t) for j,t in u)**2
                cost += w*root(F(sq,D*(18*UNIT)**2))
            bound = max(bound, cost/scale+REST)
    high = (bound**2-TARGET**2)/(2*TARGET)
    print('Mixed residual <=', decimal(bound,True), 'large-B cut <=', decimal(high,True))
    require(bound<=F(2548099447,10**12) and high<BMAX)
    require(root(bound**2+BMAX**2)-BMAX < F(986,10**6))


def separator(data):
    require(all(type(i)==type(z)==int and 0<=i<=M for i,z in data))
    mass = sum(abs(z) for i,z in data)
    sq = sum(a*b*GRID[i][j] for i,a in data for j,b in data)
    require(sq+2*mass**2 <= UNIT**2*D)
    f = [sum(row[i]*z for i,z in data) for row in GRID]
    error = 2*mass
    lower = F(1)
    for i,s in CELLS:
        a = max(0,min(M-3,i-1))
        for row in cubic_rows(i-a):
            z = s*dot(row,f[a:a+4])-sum(map(abs,row))*error
            lower = min(lower,F(z,18*D*UNIT)-REST)
    print('Separator margin >=', decimal(lower), 'required', decimal(COS*BMAX))
    require(lower >= F(543889228,10**12) >= COS*BMAX)
    absolute=F(0)
    for i in range(M):
        a=max(0,min(M-3,i-1))
        for row in cubic_rows(i-a):
            value=abs(dot(row,f[a:a+4]))+sum(map(abs,row))*error
            absolute=max(absolute,F(value,18*D*UNIT)+REST)
    print('Global absolute response <=',decimal(absolute,True))
    mass=(lower-ANGLES[1]*F(3036,10**6))/(absolute+lower)
    print('Admissible outside mass >=',decimal(mass))
    require(absolute <= F(917347291,10**12) and mass>F(1,100))
    return f,error


def factors(intervals,reverse):
    """Corners of the two independent root intervals, on a common scale."""
    maxima = [(M-a,M-b) if reverse else (a,b) for a,b in intervals]
    scale = prod(M-t for pair in maxima for t in pair)
    out = []
    for roots in product(*maxima):
        p = [scale//prod(M-t for t in roots)]
        for t in roots:
            p = mul(p, [M-t,-1] if reverse else [-t,1])
        out.append(p)
    return out,scale

def controls(i,polys,numerators,grid):
    # Control vector = [d_A, d_B, d_C, U_A, U_B, U_C, C*v_tilde].
    a = max(0,min(M-3,i-1))
    vrows = cubic_rows(i-a)
    ix = {j:b for b,j in enumerate(grid)}
    brow = bernstein(i,9)
    qc = [[dot(row,q) for row in brow] for q in polys]
    pc = [[[dot(row,col) for col in zip(*P)] for row in brow] for P in numerators]
    rows = []
    for order in range(12):
        vecs = [[0]*len(grid) for _ in range(4)]
        d = [0]*3
        for j in range(max(0,order-3),min(order,8)+1):
            k = order-j
            w = comb(8,j)*comb(3,k)*(ELEVATE//comb(11,order))
            for l in range(3):
                t = w*qc[l][j]
                d[l] += 18*t
                for node,coeff in zip(NODES,pc[l][j]):
                    vecs[l][ix[node]] -= 18*w*coeff
                for b,c in enumerate(vrows[k]):
                    vecs[l][ix[a+b]] += t*c
                    if l==2:
                        vecs[3][ix[a+b]] += t*c
        require(d[2] == d[0]+d[1])
        rows.append(d+sum(vecs,[]))
    return rows


def check_box(polys,numerators,f,fe):
    sines = [root(1-c*c) for c in ANGLES]
    largest = [F(0)]*len(ANGLES)
    checks = 0
    for i,sgn in CELLS:
        a = max(0,min(M-3,i-1))
        grid = NODES+sorted(set(range(a,a+4))-set(NODES))
        G = [[GRID[j][k] for j in grid] for k in grid]
        fc = [f[j] for j in grid]
        n = len(grid)
        for row in controls(i,polys,numerators,grid):
            checks += 1
            d = row[:3]
            require(d[2] > 0)
            v = [row[3+j*n:3+(j+1)*n] for j in range(4)]
            total = F(0)
            for j,u in enumerate(v[:3]):
                mass = sum(map(abs,u))
                sq = F(dot(u,[dot(u,r) for r in G])+2*mass**2,D)
                if j==2:
                    proj = F(max(0,abs(dot(u,fc))-mass*fe),D*UNIT)
                    tail = root(sq-proj**2)
                else:
                    total += root(sq)
            signal = F(sgn*dot(v[3],fc)-sum(map(abs,v[3]))*fe,D*UNIT)
            for j,(cos,sin) in enumerate(zip(ANGLES,sines)):
                cost = total+sin*tail-cos*signal
                cost += REST*(sum(map(abs,d))+cos*d[2])
                largest[j] = max(largest[j],cost/d[2])
    return largest,checks


def main():
    fdata,pp,w = json.loads((HOME/'verify_directions.json').read_text(encoding='ascii'))
    mixed_projection()
    f,error = separator(fdata)
    require(len(pp)==8 and len(w)==3 and all(len(a)==16 for a in w))
    p = [power_basis(c) for c in pp]
    L,sL = factors(BOXES[:2],False)
    R,sR = factors(BOXES[-2:],True)

    worst,checks = [F(0)]*len(ANGLES),0
    for k,(i,j) in enumerate(product(range(4),repeat=2)):
        A = [v*sL for v in mul(R[j],p[i])]
        B = [v*sR for v in mul(L[i],p[4+j])]
        q = [A,B,add(A,B)]
        require(all(len(row[k])==len(NODES) and all(type(u)==int and u>0 for u in row[k]) for row in w))
        P = [fitted(poly,row[k],NODES) for poly,row in zip(q,w)]
        top,n = check_box(q,P,f,error)
        worst = list(map(max,worst,top))
        checks += n
        print('Corner',i,j,'costs <=',*(decimal(v,True) for v in top),flush=True)
    print('Total controls',checks,'worst <=',*(decimal(v,True) for v in worst))
    require(checks==3072)
    require(worst[0]<=F(984047251,10**12))
    require(worst[1]<=F(998900919,10**12))


if __name__ == '__main__':
    main()
