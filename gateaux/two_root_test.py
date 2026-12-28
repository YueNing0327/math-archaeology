"""Two-root moving-ball bound, exact rational replay for arbitrary finite lists."""
from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from uncentered_prices import parameters
from verify_correlation import require

_, A, PRICES = parameters()
TAIL = Q(617, 1000)**2
DATA = json.loads(Path(__file__).with_suffix('.json').read_text('ascii'))

CASES = [(1570, 1505, Q(6, 1000), Q(195, 1000)), (1495, 1450, Q(0), Q(0))]


@lru_cache(None)
def vec(key):
    require(type(key) is int and 0 <= key < len(DATA['vectors']))
    a = DATA['vectors'][key]
    require(len(a) == 7 and all(type(v) is int and v >= 0 for v in a) and sum(a) > 0)
    return tuple(Q(v, sum(a)) for v in a)


@lru_cache(None)
def price7(key):
    l = vec(key)
    main = tuple(x*x for x in l)
    return main, (1+sum(main))/2


@lru_cache(None)
def price6(key):
    m = vec(key)
    if not m[0]:
        # Marker: a tangent at six positive eigenvalues, not seven.
        require(min(m[1:]) > 0)
        main = tuple(x*x for x in m[1:])
        inactive = (1+sum(main))/2
        return (inactive,)+main, inactive
    require(min(m) > 0)
    p2, p3 = sum(t*t for t in m), sum(t**3 for t in m)
    e2 = (1-p2)/2
    e3 = (1-3*p2+2*p3)/6
    return tuple(t*t*(1-t-e2)/e2**2 for t in m), 1-e3/e2**2


def tangent(row, w):
    speed, l, m = row
    require(type(speed) is int and speed >= 0)
    s = Q(speed, 10**10)
    u, u0 = price7(l)
    v, v0 = price6(m)
    nu = max((a+s*s*b)/t for a, b, t in zip(u, v, w, strict=True))
    extra = max(0, u0+s*s*v0-nu)
    require(nu > 0)
    return s, nu, extra


def verify_pair(table, Z, h, C):
    i, j, k, offers, tree = table
    require(1 <= i <= 8 and 0 <= j < i and type(k) is int and 0 <= k <= 48)
    R = Z*Z
    a, b = PRICES[i], PRICES[j]
    require(2**k*a >= A and b >= a > 0)
    prices_left = [p for u, p in enumerate(PRICES) if u != i and u != j]
    cuts = {int(id_):tangent(row, prices_left) for id_, row in offers.items()}

    def one(node, x, y, lo, hi, depth):
        if y < lo:
            return 0, depth
        if type(node) is list:
            axis, left, right = node
            if axis == 'x':
                p = (x+y)/2
                res1, res2 = one(left,x,p,lo,hi,depth+1), one(right,p,y,lo,hi,depth+1)
            else:
                require(axis == 'b')
                p = (lo+hi)/2
                res1, res2 = one(left,x,y,lo,p,depth+1), one(right,x,y,p,hi,depth+1)
            return res1[0]+res2[0], max(res1[1],res2[1])
        require(type(node) is int and node in cuts)
        s, nu, extra = cuts[node]
        V = nu*(b-a)
        # Fixed X: rule out H - V*t >= 2*s*sqrt(C*X+h^2*(X-t)*(1-t/R)).
        def edge(X):
            t = min(hi, X)

            H = nu*(A-a*(X+R))+X-C+extra*TAIL
            if H < V*lo:
                return
            if V > 0:
                t = min(t, H/V)
            require(lo <= t)
            u = 4*s*s*h*h/R
            aa = u-V*V
            bb = 2*V*H-u*(X+R)
            cc = 4*s*s*(C+h*h)*X-H*H
            def test(t):
                require((aa*t+bb)*t+cc > 0)
            test(lo)
            test(t)
            if aa > 0 and 2*aa*lo < -bb < 2*aa*t:
                require(4*aa*cc > bb*bb)

        # Fixed t: convex in X; along X=t it is convex too.
        try:
            edge(max(lo,x))
            edge(y)
            if max(lo,x)<hi<y:
                edge(hi)
        except Exception as err:
            raise ArithmeticError((i,j,node,x,y,lo,hi)) from err
        return 1, depth

    return one(tree, Q(0), Q(2**k), Q(0), R, 0)


def check():
    require(TAIL < 1)
    require(len(DATA['tables']) == len(CASES))
    require(Q(234306, 100000)**2 < 1+2*Q(2245, 1000))
    for rows, case in zip(DATA['tables'], CASES):
        z0, shift, eta, D = case
        Z, h = Q(z0, 1000), Q(shift, 1000)
        require(eta*(Q(2245, 1000)+h) < 1)
        C = 2*(Z+h)-eta*(Z+h)**2-D/(1+eta)-h*h
        require(C > 0 and Z**2 > TAIL)
        require([(j, i) for i, j, *_ in rows] ==
                [(j, i) for i in range(1, 9) for j in range(i)])
        sizes = [verify_pair(row, Z, h, C) for row in rows]
        print('Z, h:', Z, h, 'C >=', (C*10**8)//1, '/ 1e8')

        print('  36 pairs, nonempty leaves:', sum(t[0] for t in sizes),
              'max depth:',max(t[1] for t in sizes))
        print('  Excluded maximizing length >=', z0, '/ 1e6')


if __name__ == '__main__':
    check()
