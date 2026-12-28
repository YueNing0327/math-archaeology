"""Rational enclosures of the price range for one repeated sign word.

Usage: python -I -B -OO -X utf8 tolerance_cost.py '++++----' 0.9
Argument 2 is the k-th-root limit, not a fixed error percentage.
The tolerance must tend to zero, and be eventually positive.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from sign_cost import classify, cost as original_cost, verify, admissible

SCALE = 10**32


@lru_cache(maxsize=256)
def cost(r):
    label, lo, hi = original_cost(r)
    return label, Q(lo*SCALE//1, SCALE), Q(-(-hi*SCALE//1), SCALE)


def sqrt_down(value):
    verify(value >= 0, 'nonnegative root')
    return Q(isqrt(value*SCALE*SCALE//1), SCALE)


def sqrt_up(value):
    low = sqrt_down(value)
    return low if low*low == value else low+Q(1,SCALE)


def interval(r, rho):
    verify(0 <= rho <= 1, 'rho outside [0,1]')
    _, a, b = cost(r)
    top = max(a,2*rho), max(b,2*rho)
    if r in (0,2) or rho <= a/2:
        return (a,b),top
    c0,c1 = a/2,b/2
    s0,s1 = sqrt_down(1-c1*c1),sqrt_up(1-c0*c0)
    y0,y1 = sqrt_down(1-rho*rho),sqrt_up(1-rho*rho)
    # D = 2*rho/(1+rho*sin(theta)-sqrt(1-rho^2)*cos(theta)).
    lo = 2*rho/(1+rho*s1-y0*c0)
    hi = 2*rho/(1+rho*s0-y1*c1)
    if rho <= c1:  # In case the transition lies inside a rounding interval.
        lo,hi = min(lo,a),max(hi,b)
    else:
        # Independent substitution into the geometric contact formula.
        z0,z1 = sqrt_down(1/rho**2-1),sqrt_up(1/rho**2-1)
        lower = 2/(sqrt_up(1+z1*z1)+s1-z0*c0)
        upper = 2/(sqrt_down(1+z0*z0)+s0-z1*c1)
        verify(upper>=lo and lower<=hi, "contact vs sector")
    verify(lo<=hi and hi-lo < Q(1,10**18) and lo<=top[1], 'enclosure')
    return (lo,hi),top


def show(pair):
    scale = 10**12
    return "[{},{}]".format(pair[0]*scale//1,-(-pair[1]*scale//1))


def report(word,rho):
    verify(bool(word) and set(word)<=set('+-'), 'one period must contain only + and -')
    r,_ = classify([1 if c=='+' else -1 for c in word])
    low,high = interval(r,rho)
    print(word, "rho", rho, "minimum x1e12", show(low), "maximum x1e12",show(high))


def replay():
    print("Tolerance tends to zero; rho is its root limit, not its magnitude.")
    for word in ('++--','++++----','++++++------','+'):
        for rho in map(Q, ('0','1/2','3/4','9/10','99/100','1')):
            report(word,rho)
    count = 0
    for r in [0]+[n for n in range(2,257) if admissible(n)]:
        lastlow,lasthigh = Q(3),Q(0)
        for j in range(101):
            low,high = interval(r,Q(j,100))
            verify(low[0]<=lastlow and high[1]>=lasthigh, 'nested endpoint ranges')
            lastlow,lasthigh = low[1],high[0]
            count += 1
    print("Cross-checked nested ranges (integer angle labels x root limits):",count)
    verify(interval(2,Q(1))==((1,1),(2,2)), 'all prices from one sign word')
    verify(interval(4,Q(1,2))[0] == cost(4)[1:], 'rigid')
    check = interval(4,Q(1))[0]
    verify(Q('1.17157287525')<check[0]<=check[1]<Q('1.17157287526'), 'continuous endpoint')


if __name__=='__main__':
    if len(sys.argv)==1:
        replay()
    elif len(sys.argv)==3:
        report(sys.argv[1],Q(sys.argv[2]))
    else:
        raise SystemExit("Expected a repeated sign word and root limit in [0,1].")
