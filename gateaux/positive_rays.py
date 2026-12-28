"""Alternating nine-point chords and eight-dimensional widths.
All verification uses integers or fractions. Python 3.10+, no external packages.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, factorial, lcm, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_circuits as spline
from verify_widths import sample, K, root
from verify_correlation import require

D = 10**38
SD = 5040*D
ZD = 10**24
ANCHORS = tuple(i*K for i in (0, 8, 24, 43, 63, 84, 103, 120, 128))
FULL = (0, 7933012, 24473249, 43392078, 63277866, 83557947,
        103386481, 120437507, 128000000)
PROJ = (0, 7905332, 24409399, 43306997, 63190583, 83482904,
        103331095, 120415832, 128000000)
SIGNS = tuple((-1)**i for i in range(9))
N = 14
STEP = 256
require(spline.D == D and K == 10**6 and N == 14)
GRID = tuple(j*K//2 for j in range(STEP+1))
mul, dot, tr = spline.mul, spline.dot, spline.tr
LOW = 10**15
ERROR = D//10**30


def gram_function(projected):
    if not projected:
        return sample
    gram = [[sample(i,j) for j in ANCHORS] for i in ANCHORS]
    adj, den = spline.inverse(gram)
    require(all(sum(map(abs, r))*D <= den*10**8 for r in adj))

    @lru_cache(None)
    def row(x):
        g = [sample(x,i) for i in ANCHORS]
        c = [dot(g,r) for r in adj]
        require(sum(map(abs,c)) <= 100*den)
        return g, c

    @lru_cache(None)
    def projected_gram(x, y):
        return dot(row(x)[0], row(y)[1])//den

    return projected_gram


def lower_bound(gram, lo):
    # Lower Gram also covers projected entries.
    adj, den = spline.inverse([[v-9*ERROR*(i == j) for j,v in enumerate(r)]
                                for i,r in enumerate(gram)])
    def quad(s):
        return dot(s, [dot(r,s) for r in adj])
    worst = quad(SIGNS)
    require(worst == max(quad((1,)+s) for s in product((1,-1), repeat=8)))
    require(worst*D*lo**2 < den)


def spline_at(rows, x):
    # Rounded only in the choice of the candidate map.
    j = min(255, x//(K//2))
    a = x - j*(K//2)
    w = [comb(7,i)*a**i*(K//2-a)**(7-i) for i in range(8)]
    return [dot(y,w)//(K//2)**7 for y in tr(rows[j])]


def map_matrix(rows, X, gram):
    # Build a projective frame mapping nine rays to their trial projections.
    adj, _ = spline.inverse(gram)
    p = [dot(y,SIGNS) for y in adj]
    n = dot(p,SIGNS)
    S = [spline_at(rows,x) for x in X]
    u = [spline.det(S[:i]+S[i+1:]) for i in range(9)]
    require(min(u)>0 and all(t*s>0 for t,s in zip(p,SIGNS)))
    Y = [[sum(u)*p[i]*SIGNS[i]*(n*(i==j)-SIGNS[i]*p[j])*ZD//(n*n*u[i])
          for j in range(9)] for i in range(9)]
    adj, den = spline.inverse(mul(tr(S),tr(S)))
    return [[t*SD//den for t in row] for row in mul(mul(tr(Y),tr(S)),adj)]


@lru_cache(None)
def lagrange(r):
    # Weighted Bernstein controls: each includes the binomial factor.
    cols = []
    for j in range(N):
        v = [1]
        for i in range(N):
            if i != j:
                # On t in [0,1], multiply by r+t-i in the homogeneous basis.
                v = [(r-i)*a + (r-i+1)*b for a,b in zip(v+[0],[0]+v)]
        den = prod(j-i for i in range(N) if j!=i)
        cols.append([a*(factorial(N-1)//den) for a in v])
    return list(tr(cols))


def inner(a, b, gram):
    # gram indexed by a-coordinates then b-coordinates
    raw = mul(mul(a,tr(gram)),b)
    return [sum(raw[j][t-j] for j in range(max(0,t-len(b)+1), min(len(a),t+1)))
            for t in range(len(a)+len(b)-1)]


def convolution(a,b):
    return [sum(a[j]*b[i-j] for j in range(max(0,i-len(b)+1),min(len(a),i+1)))
            for i in range(len(a)+len(b)-1)]


def positive(values, depth=0):
    if min(values)>0:
        return depth
    require(depth<32 and values[0]>0 and values[-1]>0)
    left, right = [], []
    n = len(values)-1
    for k in range(n+1):
        left.append(values[0] << (n-k))
        right.append(values[-1] << (n-k))
        values = [a+b for a,b in zip(values, values[1:])]
    return max(positive(left, depth+1), positive(right[::-1], depth+1))


def remainder():
    bell = [1]
    for r in range(N):
        bell.append(sum(comb(r,i)*v for i,v in enumerate(bell)))
    return Q(272*bell[N]*factorial(N-1), 400*STEP**N)*root(Q(comb(2*N,N),4**N))


def certify(rows, projected, X, lo, hi):
    require(len(X) == 9 and 0 <= X[0] and X[-1] <= 128*K)
    require(all(a < b for a,b in zip(X,X[1:])) and 0 < lo < hi)
    g = gram_function(projected)
    gram = [[g(x,y) for y in X] for x in X]
    lower_bound(gram, lo)
    Z = map_matrix(rows, X, gram)
    # A=<v,Z S>, B=<Z S,Z S>, C=<v,v>.  Here v is interpolated.
    vd, zd = factorial(N-1), SD*ZD
    da, db, dc = D*vd*zd, D*zd**2, D*vd**2
    require(da**2 == db*dc and da**2 % 10**21 == 0)
    margin = da**2//10**21
    cap = ((hi-remainder())**2*dc)//1
    require(0 < remainder() < Q(61,10**18) < hi < 1)
    peak = 0
    n = 2*(N-1+7)
    common = lcm(*(comb(n,j) for j in range(n+1)))
    for cell in range(256):
        offset = min(257-N,max(0,cell-N//2+1))
        nodes = GRID[offset:offset+N]
        V = lagrange(cell-offset)
        W = [[comb(7,j)*x for x in r] for j,r in enumerate(mul(rows[cell],Z))]
        for arr, d in [(V,vd),(W,zd)]:
            require(all(sum(map(abs,r)) <= 5000*d*comb(len(arr)-1,j)
                        for j,r in enumerate(arr)))
        cross = [[g(x,y) for y in X] for x in nodes]
        local = [[g(x,y) for y in nodes] for x in nodes]
        a = inner(V,W,cross)
        b = inner(W,W,gram)
        c = inner(V,V,local)
        for vec, d in [(a,da),(b,db),(c,dc)]:
            require(all(d*comb(len(vec)-1,j) < 10*m < 50*d*comb(len(vec)-1,j)
                        for j,m in enumerate(vec)))
        r = [x-cap*comb(len(c)-1,i) for i,x in enumerate(c)]
        scaled = [(x-y)*(common//comb(n,i))-margin*common
                  for i,(x,y) in enumerate(zip(convolution(a,a),convolution(b,r), strict=True))]
        peak = max(peak, positive(scaled))
    print('P0' if projected else 'Full', ': alternating chord and width between',
          lo*LOW//1, 'and', hi*LOW//1, 'over',LOW)
    print('256 cells, degree', n, 'max depth', peak)


def main():
    _, rows = spline.positive_curve()
    require(len(rows)==256)
    print('Interpolation error times 1e18, ceiling:', -(-remainder()*10**18//1))
    certify(rows, False, FULL, Q(606659961676,LOW), Q(606659961677,LOW))
    certify(rows, True, PROJ, Q(606593032422,LOW), Q(606593032423,LOW))


if __name__ == '__main__':
    main()
