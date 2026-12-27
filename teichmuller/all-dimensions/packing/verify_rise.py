"""Outward scalar certificate for the opposite-angle theorem in rise.md.
Integer and rational verification; floating point is used only to *propose*
a rational point of tangency to the concave objective in t.
"""
from fractions import Fraction as Q
from argparse import ArgumentParser
from functools import lru_cache
from math import log
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'finite-threshold'))
from ramp_constants import interval, log_bounds, SCALE
from verify_one_angle import sqrt_down, cbrt_down

P = Q('9.411')
G = Q('.895')
BANDS = [
    ('.01', '.165', '.038'),
    ('.165', '.188', '.055'),
    ('.188', '.245', '.068'),
    ('.245', '.40', '.13'),
    ('.40', '.63', '.25'),
    ('.63', '.75', '.27'),
    ('.75', '.85', '.31'),
    ('.85', '.92', '.35'),
    ('.92', '1', '.38'),
    ('1', '1', '.38'),   # L>=1 reduced to L=1 with logarithmic late price
]


@lru_cache(None)
def omega(v):
    return G*(1-(1-v)**10/(1-Q('.589')*v))


@lru_cache(None)
def neglog_lo(t):
    return Q(-log_bounds(interval(t)).hi, SCALE)


@lru_cache(None)
def neglog_hi(t):
    return Q(-log_bounds(interval(t)).lo, SCALE)


@lru_cache(None)
def chi_lo(L):
    return 2*sqrt_down(1/L)


@lru_cache(None)
def subsidy(L, tau):
    a = sqrt_down(tau)
    return min(chi_lo(L)*a/(1+a), tau*neglog_lo(tau*L)/(1-tau))


def floor_cost(a, lo, hi):
    # min u+2a/sqrt(u) on [lo,hi], where a>=0
    if a*a <= lo**3:
        return lo+a*chi_lo(lo)
    if a*a >= hi**3:
        return hi+a*chi_lo(hi)
    return 3*cbrt_down(a*a)


def point_tangent(a, w, D):
    # Maximise (1-t)w+(3-D)t-(t-a)log(t) on a<=t<=1.
    left, right = float(a), 1.
    z = 2.-float(D+w)
    aa=float(a)
    for _ in range(23):
        mid = (left+right)/2
        if z-log(mid)+aa/mid > 0:
            left = mid
        else:
            right = mid
    t = Q(max(1,round(right*10**8)),10**8)
    assert t > 0
    n = neglog_hi(t)
    # At both endpoints x, upper bound -(x-a)log(t) by (x-a)n.
    def f(x):
        return (1-x)*w+(3-D)*x+(x-a)*n+(t-x)*(1-a/t)
    return max(f(a),f(1))


def slab(lo, hi, a, b, tau, early):
    w = omega(b)
    if early:
        A = subsidy(hi, tau)
        if A >= Q('.59') or w-A <= a:
            return True
        w -= A
        cost = lo
    else:
        if lo >= Q('.7') and b <= Q('.001'):
            return True
        if lo==hi==1:
            u = max(tau,a)
            cost = 1 + u - tau + a*neglog_lo(u)
        else:
            cost = (1-tau)*lo+floor_cost(a,tau*lo,hi)-a*chi_lo(hi)
    D = chi_lo(hi)
    return point_tangent(a,w,D) <= cost


def run(lo, hi, tau, early, refine):
    stack = [(lo, hi, Q(0), Q(1), 0, refine)]
    leaves = depth = 0
    while stack:
        l,h,a,b,d,k = stack.pop()
        ok = slab(l,h,a,b,tau,early)
        if ok and not k:
            leaves += 1
            depth = max(depth,d)
            continue
        if d > 55:
            raise ArithmeticError((l,h,a,b,early))
        k -= int(ok)
        if h-l > 2*(b-a):
            m=(l+h)/2
            stack.extend([(l,m,a,b,d+1,k),(m,h,a,b,d+1,k)])
        else:
            m=(a+b)/2
            stack.extend([(l,h,a,m,d+1,k),(l,h,m,b,d+1,k)])
    return leaves,depth


def constants():
    assert Q('1.001')*(1-1/P) <= G and G*P < 9
    x=Q('.777')
    assert x**8411*(G*P)**1000 > 1 and G-1+(1-1/P)*x < Q('.59')
    assert Q(17,297) < (Q('.39')*33/17)**10
    assert Q('.62996')**3 < Q(1,4) < Q('.63')**3
    assert 3*Q('.62996')-Q('.38')*Q('.64')-Q('1.25') > Q('.396')
    assert Q(1,2)*Q('2.5')**3 < 8
    assert neglog_hi(Q('.01')) < 9
    assert neglog_hi(Q('.05')) < 3
    assert Q('.95')-Q('.05')*3 > 9*Q('.05')
    assert neglog_lo(Q('.38')) > Q('.96')
    assert subsidy(Q(1),Q('.38')) > Q('.59')
    assert Q('.7')+Q('.5')*(chi_lo(Q('.7'))-3-neglog_hi(Q('.5'))) > Q('.03')
    assert Q(9**2,4)/Q('.03')*Q('.001') < Q('.9')
    prev = Q('.01')
    for l,h,t in BANDS:
        a,b,tau = map(Q,(l,h,t))
        assert prev == a <= b <= 1 and 0 < tau <= Q('.38')
        assert b <= Q(4,9) or subsidy(b,tau)>Q('.59')
        prev = b
    assert prev == 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=(0,1,2),default=0)
    refine = parser.parse_args().refine
    constants()
    total = 0
    for row in BANDS:
        pair = [run(*map(Q,row),e,refine) for e in (True,False)]
        print(row,*pair,flush=True)
        total += sum(n for n,_ in pair)
    print('PASS:',total,'closed boxes, order x,z; both opposing charges x1.001.')
