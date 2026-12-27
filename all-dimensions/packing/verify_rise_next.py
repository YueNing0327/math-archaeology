"""Rational verification of rise-next.md.  Reuses the tangent and radical
bounds from verify_rise.py.  Only the proposal for a tangent uses floats.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache

from verify_rise import (
    constants as previous_constants, chi_lo, floor_cost, neglog_hi, neglog_lo,
    omega, point_tangent, sqrt_down,
)


PAY = Q('.6')
BANDS = [
    ('.01', '.2', '.035'),
    ('.2', '.4', '.055'),
    ('.4', '.7', '.08'),
    ('.7', '1', '.08'),
    ('1', '1', '.08'),
]


def constants():
    previous_constants()
    # s>2L: Q_mod dominates the entire net charge.
    assert neglog_lo(Q('.5')) > Q('.693') and neglog_hi(Q('.5')) < Q('.694')
    assert Q('1.414')**2<2
    assert Q('.59')**2/2<Q('.175')<Q('.193')
    assert 2*Q('1.414')-2-2*Q('.325')>0
    assert Q('.193')+2*Q('.414')-Q('.694') > Q('.325')
    u=Q('7.5')
    assert neglog_hi(1/u)<Q('2.02')
    assert Q('.193')+2*(u-1-Q('2.02'))>Q('.325')*u*u/2>9
    assert Q('2.22') < Q('.4')*Q('8.411')
    assert Q('1.001')+1/Q('8.411')>2*Q('.55994')
    # e monotonicity
    assert Q('.33')*Q('1.65')**3 < Q('1.2')**3
    assert PAY*chi_lo(Q('.08')) > 3
    assert PAY*neglog_lo(Q('.36')) > Q('.4')
    assert PAY*neglog_lo(Q('.08')) > 1
    # early: R <= min(.325,.59d)
    assert Q('.325')*Q('.59') < 4*PAY*Q('.08')*Q('.4')*neglog_lo(Q('.08'))
    assert PAY*neglog_lo(Q('.08')) > Q('.9')
    for l,h,tau in BANDS:
        assert Q('.035') <= Q(tau) <= Q('.08')
        assert Q(h)<=Q('.4') or Q(tau)==Q('.08')
        assert (1-Q(tau))*Q(l) > 0


def column_angular():
    # (1-r)*omega(r) <= 2.22*r*log(1/r). Small r: use omega<=9r.
    # r>=.41 follows from -log(r)>=1-r and omega<=.895.
    c=Q('2.22')
    assert neglog_lo(Q(1,64))*c>9 and c*Q('.41')>Q('.895')
    stack=[(Q(1,64),Q('.41'))]
    leaves=0
    while stack:
        a,b=stack.pop()
        if (1-a)*omega(b)<=c*min(a*neglog_lo(a),b*neglog_lo(b)):
            leaves+=1
            continue
        assert b-a>Q(1,10**7)
        m=(a+b)/2
        stack.extend([(a,m),(m,b)])
    return leaves


def global_angular():
    # sup_{v<=t<=1} (1-t)Omega(v)+v log(t).
    # For v>=l and Omega(v)<=w this is at most w-l+l log(l/w)
    # if w>l>0. Small v just uses 9v.
    stack = [(Q(0), Q(1))]
    leaves = 0
    while stack:
        l,h=stack.pop()
        w=omega(h)
        ok = w <= Q('.325') or w <= l
        if not ok and l>0:
            ok = w-l-l*neglog_lo(l/w) <= Q('.325')
        if ok:
            leaves+=1
            continue
        if h-l < Q(1,10**8):
            raise ArithmeticError((l,h,w))
        mid=(l+h)/2
        stack.extend([(l,mid),(mid,h)])
    return leaves


@lru_cache(None)
def early_coefficient(l,tau):
    return 2*sqrt_down(PAY*tau*neglog_lo(tau)*l)


def slab(lo,hi,a,b,tau,early):
    w=omega(b)
    D=chi_lo(hi)
    if early:
        w-=early_coefficient(lo,tau)
        if w<=a:
            return True
        cost=lo
    else:
        if lo>=Q('.7') and b<=Q('.001'):
            return True
        if lo==hi==1:
            u=max(tau,PAY*a)
            cost=1+u-tau+PAY*a*neglog_lo(u)
        else:
            cost=(1-tau)*lo+floor_cost(PAY*a,tau*lo,hi)-PAY*a*D
    return point_tangent(a,w,D)<=cost


def run(lo,hi,tau,early,refine):
    stack=[(lo,hi,Q(0),Q(1),0,refine)]
    leaves=depth=0
    while stack:
        l,h,a,b,d,k=stack.pop()
        ok=slab(l,h,a,b,tau,early)
        if ok and not k:
            leaves+=1
            depth=max(depth,d)
            continue
        if d>55:
            raise ArithmeticError((l,h,a,b,early))
        k-=int(ok)
        if h-l>2*(b-a):
            m=(l+h)/2
            stack.extend([(l,m,a,b,d+1,k),(m,h,a,b,d+1,k)])
        else:
            m=(a+b)/2
            stack.extend([(l,h,a,m,d+1,k),(l,h,m,b,d+1,k)])
    return leaves,depth


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--refine",type=int,choices=(0,1,2),default=0)
    refine=parser.parse_args().refine
    constants()
    print("whole-line angle", global_angular(), "closed intervals", flush=True)
    print("column angle",column_angular(),"closed intervals",flush=True)
    total=0
    prev=Q('.01')
    for row in BANDS:
        l,h,tau=map(Q,row)
        assert prev==l<=h<=1
        prev=h
        pair=[run(l,h,tau,e,refine) for e in (True,False) if not e or h<=Q('.4')]
        print(row,*pair,flush=True)
        total+=sum(n for n,_ in pair)
    assert prev==1
    print('PASS:',total,'closed boxes : 40% internal and 100% external logs reserved.')
