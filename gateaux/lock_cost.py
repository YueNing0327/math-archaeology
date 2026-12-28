"""Four plus, four minus. Lock mask starts at k=0: 1 fixed, 0 free.
python -I -B -OO -X utf8 lock_cost.py 1100 0.9
The second argument is the root limit of a tolerance tending to zero.
"""
from functools import lru_cache
from fractions import Fraction as Q
from pathlib import Path
from math import factorial
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from sign_cost import pi_bounds, cos_bounds, verify
from tolerance_cost import sqrt_down, sqrt_up, interval
from parity_locks import free_fraction

SCALE = 10**26


def down(x):
    return Q(x*SCALE//1,SCALE)


def up(x):
    return -down(-x)


def sine_bounds(x):
    verify(0 <= x <= 1, "sine range")
    partial = sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(14))
    return partial, partial+x**29/factorial(29)


def fractions(mask):
    verify(bool(mask) and set(mask) <= {'0','1'}, 'lock mask must use 0 and 1')
    n = len(mask)
    if n%2:
        p = Q(mask.count('0'),n)
        return p,p
    return tuple(Q(mask[j::2].count('0'),n//2) for j in (0,1))


@lru_cache(None)
def price_from_locks(p):
    verify(0<=p<=1, "free fraction")
    if p==0:
        return sqrt_down(Q(2)),sqrt_up(Q(2))
    if p>=Q(1,2):
        return 4-2*sqrt_up(Q(2)),4-2*sqrt_down(Q(2))
    lower,upper = pi_bounds()
    x0,x1 = down(lower*p/2), up(upper*p/2)
    s0,s1 = down(sine_bounds(x0)[0]), up(sine_bounds(x1)[1])
    c0,c1 = down(cos_bounds(x1)[0]), up(cos_bounds(x0)[1])
    lo = sqrt_down(Q(2))*(c0+s0)/(1+s1)
    hi = sqrt_up(Q(2))*(c1+s1)/(1+s0)
    # Cross-check by a separate enclosure of cos(pi/4 - pi*p/2).
    y0,y1 = down(lower*(1-2*p)/4),up(upper*(1-2*p)/4)
    verify(2*cos_bounds(y1)[0]/(1+s1) <= hi and
           2*cos_bounds(y0)[1]/(1+s0) >= lo, 'independent trigonometric enclosure')
    verify(hi-lo<Q(1,10**20), 'precision')
    return down(lo),up(hi)


@lru_cache(None)
def price_from_precision(rho):
    return interval(4,rho)[0]


def ranges(mask,rho):
    verify(0<=rho<=1,'root limit out of range')
    pair = fractions(mask)
    lock = price_from_locks(min(pair))
    precision = price_from_precision(rho)
    small = tuple(max(a,b) for a,b in zip(lock,precision))
    large = tuple(max(a,2*rho if '0' in mask else 0)
                  for a in price_from_locks(Q(0)))
    verify(small[0]<=large[1],"inconsistent range")
    return pair,small,large


def show(bounds):
    return '[{},{}]'.format(bounds[0]*10**12//1, -(-bounds[1]*10**12//1))


def report(mask,rho):
    (even,odd),low,high = ranges(mask,rho)
    print("mask", mask, "rho", rho, "even/odd free", even,odd)
    print("  min J x1e12",show(low),"max J x1e12",show(high))
    print("  best half-width at d0, x1e12", show((2/low[1],2/low[0])))

def checks():
    for mask in ("1010","1100","001111","010111","00000011","1111","0"):
        report(mask,Q(1))
    report("1100",Q(9,10))
    report("001111",Q(9,10))
    report("001111",Q(99,100))
    count=0
    for n in range(1,17):
        for bits in range(1<<n):
            mask=format(bits,'0'+str(n)+'b')[::-1]
            p=fractions(mask)
            verify(min(p)==free_fraction(n,bits),'parity comparison')
            verify(fractions(mask*2)==p,'repeating same rule')
            count+=1
    print("Parity and mask repetition checks:",count)
    count=0
    for m in range(1,51):
        last=Q(2)
        for f in range(m+1):
            pair = price_from_locks(Q(f,m))
            verify(pair[0]<=last,'nonincreasing')
            last=pair[1]
            count+=1
    print("Ratio checks, m=1..50:",count)
    for mask in ("1100","001111","010111","1010","0","1"):
        l0,h0=Q(3),Q(0)
        for j in range(101):
            _,low,high=ranges(mask,Q(j,100))
            verify(low[0]<=l0 and high[1]>=h0,'nested')
            l0,h0=low[1],high[0]
    print("Precision checks: 606 nested ranges")
    verify(ranges("1100",Q(1))[1][1] < Q("1.171573"),"balanced")
    verify(ranges("1010",Q(1))[1][0] > Q("1.414213"),"even locked")
    verify(ranges("001111",Q(1))[1][1] < Q("1.287902"),"two thirds")


if __name__=='__main__':
    if len(sys.argv)==1:
        checks()
    elif len(sys.argv)==3:
        report(sys.argv[1],Q(sys.argv[2]))
    else:
        raise SystemExit("Give a periodic lock mask (1 fixed, 0 free) and root limit in [0,1].")
