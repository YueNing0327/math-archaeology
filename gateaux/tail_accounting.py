"""Combine eight-face bounds with a lower bound on the tail of the spectrum."""
from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from uncentered_prices import parameters
from face_prices import budget, TABLES, T
from verify_correlation import require

_, OLD_A, OLD_PRICES = parameters()
TAIL = Q(617, 1000)**2
DATA = json.loads(Path(__file__).with_suffix('.json').read_text('ascii'))

CASES = [(1550, 1485, Q(6, 1000), Q(195, 1000), True),
         (1568, 1504, Q(6, 1000), Q(195, 1000), False),
         (1491, 1430, Q(0), Q(0), False)]
LARGE = Q(489,10000)
SMALL = Q(1,50)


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



def constants():
    # Eight-face radius and trace at z >= 1.550 for nine independent columns.
    z, r = Q('1.55'), Q('.016')
    for j in range(2):
        A, _ = budget(j)
        inverse_sum = Q(sum(TABLES[j]['roots'][1:]), T)**2/A
        require(inverse_sum > Q('.659'))
        upper = 1/(2*r*z+r*r)+(1+Q('1.44'))/z**2-inverse_sum
        require(upper < 1/LARGE)
    # Arbitrary number of columns. Moment bound from a ray decomposition.
    z = Q('1.46')
    eps,c = Q('.10'), Q('.994')
    upper_root = Q('.142')
    require(upper_root**2 > SMALL and SMALL/z**2 < eps**2 and c*c < 1-eps**2)
    cutoff, err, slope = Q('2.66'), Q('.56'), Q('2.90')
    require(1+2*(c*cutoff-eps*err)-(eps*cutoff+err)**2 > Q('2.34306')**2)

    require(cutoff > Q('2.245') and slope*(err-upper_root)>cutoff-z*c)
    v = Q('1.5')
    require(z*v*v > cutoff+slope*upper_root*v)
    require(SMALL*(v*v+eps**2) < 2*r*(z-eps*upper_root))
    print('Tail lower bounds (x 1e4):', int(LARGE*10**4), int(SMALL*10**4))


def tangent(row, w, j, local):
    speed, l, m = row
    require(type(speed) is int and speed >= 0)
    s = Q(speed, 10**10)
    u, u0 = price7(l)
    v, v0 = price6(m)
    nu = max((a+s*s*b)/t for a, b, t in zip(u, v, w, strict=True))
    require(nu > 0)
    if local:
        saving = nu-u[0]-s*s*v[0] if j else Q(0)
        require(saving >= 0)
        return s, nu, -saving*LARGE, Q(0)
    tail = u0+s*s*v0-nu
    if j:
        require(u[0]+s*s*v[0] <= u0+s*s*v0)
    if tail >= 0:
        return s, nu, tail*TAIL, Q(0)
    return s, nu, tail*SMALL, (-tail if not j else Q(0))


def verify_pair(table, Z, h, C, local):
    i, j, k, offers, tree, frame = table
    require(1 <= i <= 8 and 0 <= j < i and type(k) is int and 0 <= k <= 48)
    if local:
        require(frame in (0,1))
        A, prices = budget(frame)
    else:
        require(frame == 2)
        A, prices = OLD_A, OLD_PRICES
    R = Z*Z
    a, b = prices[i], prices[j]
    require(2**k*a >= A and b >= a > 0)
    prices_left = [p for u, p in enumerate(prices) if u != i and u != j]

    cuts = {int(key):tangent(row, prices_left, j, local) for key,row in offers.items()}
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
        s, nu, intercept, rate = cuts[node]

        def segment(X, left, right, constant, slope):
            if left > right:
                return
            H = nu*(A-a*(X+R))+X-C+constant
            V = nu*(b-a)-slope
            if V > 0:
                right = min(right, H/V)
            elif V < 0:
                left = max(left, H/V)
            elif H < 0:
                return
            if left > right:
                return
            u = 4*s*s*h*h/R
            aa = u-V*V
            bb = 2*V*H-u*(X+R)
            cc = 4*s*s*(C+h*h)*X-H*H
            for t in (left,right):
                require((aa*t+bb)*t+cc > 0)
            if aa > 0 and 2*aa*left < -bb < 2*aa*right:
                require(4*aa*cc > bb*bb)

        # The affine correction has one possible kink, at t = SMALL.
        for X in {max(lo,x), y, min(max(hi,x),y), min(max(lo,x,SMALL),y)}:
            if X < lo:
                continue
            t = min(hi,X)

            segment(X, lo, min(t,SMALL), intercept, rate)
            segment(X, max(lo,SMALL), t, intercept+rate*SMALL, 0)
        return 1, depth
    return one(tree,Q(0),Q(2**k),LARGE if local and not j else Q(0),R,0)


def check():
    constants()
    require(TAIL < 1 and len(DATA['tables']) == len(CASES))
    require(Q(234306, 100000)**2 < 1+2*Q(2245, 1000))
    for rows, case in zip(DATA['tables'], CASES):
        z0, shift, eta, D, local = case
        Z, h = Q(z0, 1000), Q(shift, 1000)
        require(Z >= (Q('1.55') if local else Q('1.46')))
        require(eta*(Q(2245, 1000)+h) < 1)
        C = 2*(Z+h)-eta*(Z+h)**2-D/(1+eta)-h*h
        require(C > 0 and Z**2 > TAIL)
        require([(j, i) for i, j, *_ in rows] ==
                [(j, i) for i in range(1, 9) for j in range(i)])
        sizes = [verify_pair(row, Z, h, C, local) for row in rows]
        print('Z, h:', Z, h, 'C floor x1e8', C*10**8//1)
        print('  36 pairs, nonempty leaves:', sum(t[0] for t in sizes),
              'max depth:',max(t[1] for t in sizes))
        print('  Excluded maximizing length >=', z0, '/ 1e6')


if __name__ == '__main__':
    check()
