"""Continuous three-change certificates for the Gateaux model. Python 3.10+.

Integers/Fractions only. The rational vector and window proposals are input data;
no floating-point eigensolver or optimization is used here.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, prod
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from verify_correlation import require, show
from verify_sample_count import M, N, T, ERR, U, PRODUCTS, root
from verify_groups import inverse

D = 10**38
S = 10**15
TARGET = Q(79, 100000)
BASIS = 10
RATE = Q(95,100)
CUSHION = Q(12,1000)
require(M == 128 and N == 34 and D*ERR < T)
# Four extra grid points to either side allow centered interpolation of
# the scalar separator residual at the ends.
width = 4*M*M
reciprocal = [width*U//(width+j*j) for j in range((2*M+4)*N+1)]


@lru_cache(None)
def sample(i, j):
    if i > j:
        return sample(j, i)
    require(-4 <= i <= j <= M+4)
    offsets = [(M+j)*b for b in range(1,N+1)]
    z = 0
    for a, row in enumerate(PRODUCTS,1):
        t = a*(M+i)
        z += sum(c*reciprocal[abs(t-s)] for c,s in zip(row, offsets))
    return z*D//T


def dot(a,b):
    require(len(a)==len(b))
    return sum(x*y for x,y in zip(a,b))


def upper(num, den):
    return -(-num//den)


def diff_rows():
    """Bernstein rows, derivative divided by k!, in unit grid coordinates."""
    m = 10
    knots = list(range(-4,6))
    # Bernstein expansion of the ten Lagrange polynomials on [0,1].
    cols = []
    for j in knots:
        v = [1]
        denominator = 1
        for i in knots:
            if i == j:
                continue
            v = [b*(1-i)-a*i for a,b in zip(v+[0], [0]+v)]
            denominator *= j-i
        cols.append([Q(z, denominator*comb(m-1,i)) for i,z in enumerate(v)])
    stencils = list(zip(*cols))
    for k in range(4):
        if k:
            stencils = [[(a-b)*Q(m-k,k) for a,b in zip(hi,lo)]
                        for lo,hi in zip(stencils,stencils[1:])]
        yield stencils


def separator(data):
    anchors = data["nodes"]
    coeff = data["separator"]
    require(len(anchors) == 18 and len(coeff) == 4)
    require(all(type(a) is int and 0 <= a <= M for a in anchors))
    require(all(len(v) == 18 and all(type(t) is int for t in v) for v in coeff))
    rows = [[sample(i,j) for j in anchors] for i in range(-4,M+5)]
    coords = [[dot(v,r) for r in rows] for v in coeff]
    G = [[dot([w[i+4] for i in anchors], v) for w in coords] for v in coeff]
    n1 = [sum(map(abs,v)) for v in coeff]
    maxnorm = [Q(53,10), Q(24,10), Q(14,10), Q(6,10)]
    for j in range(4):
        require(Q(G[j][j]+2*n1[j]**2,D*S*S) <= maxnorm[j]**2)
    # Errors of (1+4z^2) <f_j,v_x> - z^j.
    residual = []
    for j, v in enumerate(coords):
        col = []
        for i,h in enumerate(v,-4):
            z = Q(i,M)-Q(1,2)
            y = M**2*((1+4*z*z)*h-D*S*z**j)
            require(y.denominator == 1)
            col.append(y.numerator)
        residual.append(col)
    bell = [1]
    for n in range(10):
        bell.append(sum(comb(n,i)*bell[i] for i in range(n+1)))
    # Bound on the normalized tenth derivative, divided by ||f_j||.
    rest = Q(272,100)*(3*bell[10]+5*bell[9]+4*bell[8])
    by_order = []
    for k, rows in enumerate(diff_rows()):
        e = [Q(0)]*4
        tails = []
        for row in rows:
            sc = prod(t.denominator for t in row)
            c = [int(t*sc) for t in row]
            size = sum(map(abs,c))
            tail = Q(sum(abs(t)*max(abs(i),abs(i-1))**10
                         for i,t in zip(range(-4,6), c)),sc*M**(10-k))*rest
            for j in range(4):
                z = max(abs(dot(c, residual[j][i:i+10])) for i in range(M))
                # Taylor remainder is bounded uniformly over all rows below.
                e[j] = max(e[j],Q((z+6*n1[j]*size*M**2)*M**k,sc*D*S*M**2))
            tails.append(tail)
        by_order.append([v+max(tails)*q for v,q in zip(e,maxnorm)])
    # If the three coefficients differ from the monic polynomial by at
    # most beta, interpolation of the residual maps that box into itself.
    beta = Q(4,1000)
    amax = [Q(1,8)+beta,Q(3,4)+beta,Q(3,2)+beta,Q(1)]
    e = [dot(row,amax) for row in by_order]
    for k,t in enumerate(e):
        show(f"normalized residual derivative {k}, upper estimate",t,t,9)
    corr = [e[0]+e[1]/2+e[2]/4, e[1]+e[2], e[2]]
    show("maximum coefficient correction, upper estimate",max(corr),max(corr),9)
    require(max(corr) <= beta)
    require(1-e[3] >= RATE)
    show("correction vector norm, upper estimate",dot(corr,maxnorm[:3]),dot(corr,maxnorm[:3]),9)
    require(dot(corr,maxnorm[:3]) <= CUSHION)
    return G, n1


def lower_rate(box, G, n1):
    """Worst normalization over the eight trilinear corners."""
    top = 0
    for i in range(8):
        a,b,c = (box[j][(i>>j)&1] - M//2 for j in range(3))
        v = [-a*b*c, M*(a*b+b*c+c*a), -M*M*(a+b+c), M**3]
        sq = dot(v, [dot(row,v) for row in G])+2*dot(n1,list(map(abs,v)))**2
        top = max(top,sq)
    radius = root(Q(top,M**6*S**2*D)) + CUSHION
    return RATE/radius


GRAPH_DEN = 3200000
COLUMN = (1,4,16,32,80,160)
SAFE = Q(9998,10000)
COEF = 10**7
UNIT = 10**13
PAD = Q(1,10**10)
require(Q(540*3,2*24*M**4) <= (1-SAFE)*TARGET)


def coordinates(data):
    raw = data["basis"]
    require(len(raw) == BASIS)
    require(all(len(v)==M+1 and all(type(t) is int for t in v) for v in raw))
    grid = [[sample(i,j) for j in range(M+1)] for i in range(M+1)]
    d = S*S*D
    # One exact, rounded Newton polar step. These rounded columns define W.
    c0 = [[dot(row,v) for row in grid] for v in raw]
    g0 = [[dot(v,c) for c in c0] for v in raw]
    transform = [[(3*d if i==j else 0)-t for j,t in enumerate(row)]
                 for i,row in enumerate(g0)]
    coeff = [[dot(row,v)//(2*d) for v in zip(*raw)] for row in transform]
    coords = [[dot(row,v) for row in grid] for v in coeff]
    norms = [sum(map(abs,v)) for v in coeff]
    require(max(norms) <= 10**5*S)
    for i,v in enumerate(coeff):
        e = sum(abs(dot(v,w)-(d if i==j else 0))+2*norms[i]*norms[j]
                for j,w in enumerate(coords))
        require(e*10**12 <= d)
    # For each cubic Bernstein control X:
    #   |y_j - <w_j,X>| <= 2/UNIT,   |X| <= 4.
    # The residual padding covers this rounding, the Gram error in |X|^2,
    # and the W^*W-I term applied to a vector of norm <= 5.
    require(4*max(norms)*UNIT <= D*S)
    require(PAD >= Q(8,D)+Q(25,10**12)+Q(220,UNIT))
    start = (SAFE*TARGET*UNIT)**2
    slope = 2*TARGET*SAFE**2*UNIT**2/COEF
    controls = []
    # For a nodal control shared by two cells take the larger denominator.
    def add(i, index, weights, h, end=False):
        size = sum(map(abs,weights))
        require(size <= 36 and sum(weights)==18)
        y = [(UNIT*dot([v[j] for j in index],weights))//(18*S*D)
             for v in coords]
        require(dot(y,y) <= 25*UNIT**2)
        sq = dot(weights, [dot([grid[j][k] for k in index],weights) for j in index])
        r = upper(sq*UNIT**2,18**2*D)-dot(y,y)+upper(UNIT**2*PAD.numerator,PAD.denominator)
        require(r >= 0)
        right = min(M,i+1)
        left = max(0,i-1) if end else i
        den = M**2 + 4*max(abs(left-M//2),abs(right-M//2))**2
        coef = (slope/(M*den*comb(3,h)))//1
        controls.append((y,(start//1)-r,coef))
    mid = {
        0: ((7,18,-9,2), (2,21,-6,1)),
        1: ((-2,15,6,-1), (-1,6,15,-2)),
        2: ((1,-6,21,2), (2,-9,18,7)),
    }
    for i in range(M+1):
        add(i,[i],[18],0,True)
        if i==M:
            break
        lo = max(0,min(i-1,M-3))
        for j, w in enumerate(mid[i-lo],1):
            add(i,list(range(lo,lo+4)),w,j)
    return controls


def drift(box):
    """Cubic Bernstein product numerators, indexed like coordinates."""
    dist = [[max(0,lo-i,i-hi) for lo,hi in box] for i in range(M+1)]
    for i in range(M):
        a,b,c = dist[i]
        d,e,f = dist[i+1]
        yield a*b*c
        yield d*b*c+a*e*c+a*b*f
        yield a*e*f+d*b*f+d*e*c
    yield prod(dist[-1])


def leaf(proposal,box,c,controls):
    require(len(proposal)==24 and all(type(t) is int for t in proposal))
    L = [[proposal[6*i+j]*u for j,u in enumerate(COLUMN)] for i in range(4)]
    gram = [[dot(v,w)+(GRAPH_DEN**2 if i==j else 0) for j,w in enumerate(L)]
            for i,v in enumerate(L)]
    det,adj = inverse(gram)
    rate = (COEF*c)//1
    require(rate > 0)
    for h,((y,start,factor),product) in enumerate(zip(controls,drift(box))):
        a,b,d,e,f,g = y[:6]
        v = [l[0]*a+l[1]*b+l[2]*d+l[3]*e+l[4]*f+l[5]*g-GRAPH_DEN*y[j+6]
             for j,l in enumerate(L)]
        # adj is symmetric. Evaluate v^T adj v with integer operations.
        x,y1,z,t = v
        u,v1,w,r = adj
        sq = (u[0]*x*x+v1[1]*y1*y1+w[2]*z*z+r[3]*t*t
              +2*(x*(u[1]*y1+u[2]*z+u[3]*t)+y1*(v1[2]*z+v1[3]*t)+w[3]*z*t))
        limit = (start + rate*factor*product)*det
        if sq > limit:
            raise ArithmeticError(("control",box,h,sq,limit))
    require(h == 3*M)


def verify_tree(tree,box,depth,G,n1,controls,counts):
    if len(tree) != 3:
        c = lower_rate(box,G,n1)
        leaf(tree,box,c,controls)
        counts[depth] = counts.get(depth,0)+1
        return
    k = tree[0]
    require(k in (0,1,2))
    lo,hi = box[k]
    require(hi-lo >= 2)
    mid = (lo+hi)//2
    for side in range(2):
        child = [list(a) for a in box]
        child[k][1-side] = mid
        # Sorted roots: tighten lower bounds forward, upper bounds backward.
        for i in (1,2):
            child[i][0] = max(child[i][0],child[i-1][0])
        for i in (1,0):
            child[i][1] = min(child[i][1],child[i+1][1])
        require(all(a<=b for a,b in child))
        verify_tree(tree[1+side],child,depth+1,G,n1,controls,counts)


def main():
    data = json.loads((HERE/"three_change_vectors.json").read_text(encoding="ascii"))
    tree = json.loads((HERE/"three_change_windows.json").read_text(encoding="ascii"))
    G,n1 = separator(data)
    box = [(0,M)]*3
    c = lower_rate(box,G,n1)
    require(c >= Q(437384079535,10**12))
    show("global numerator rate",c,c,12)
    controls = coordinates(data)
    counts = {}
    verify_tree(tree,box,0,G,n1,controls,counts)
    leaves = sum(counts.values())
    print("Leaf counts by depth:",sorted(counts.items()))
    print("Root windows:",leaves,"control checks:",leaves*len(controls))
    print("Certified: at most three sign changes, seven-point gap <=",TARGET)


if __name__ == "__main__":
    main()
