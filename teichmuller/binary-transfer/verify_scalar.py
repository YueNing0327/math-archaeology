"""Rational certificates for the 4D transfer. Python >= 3.9, no dependencies."""
from fractions import Fraction as Q
from math import isqrt
from functools import lru_cache

P=Q(131,10)
G=1-1/P
SCALE=10**12

def check(flag):
    if not flag:
        raise ArithmeticError('interval certificate failed')

def sqrt_down(t):
    return Q(isqrt(t.numerator*SCALE**2//t.denominator),SCALE)

def sqrt_up(t):
    return sqrt_down(t)+Q(1,SCALE)

def d2(t,root):
    return 2*root(2/t)-3 if t<=Q(1,2) else 1/t-1

@lru_cache(None)
def omega(q):
    # (1-q)^.1 >= 1 + ((.5^.1)-1)*2q >= 1 - (7/50)q for q<=.5
    return G*(1-(1-q)**13*(1-Q(7,50)*q)) if q<=Q(1,2) else G

def prove(length,c):
    # for q <= 1/100: (P-1)*q <= (2*sqrt(2*q)-3*q)/(1-q)
    # for q >= 1/(2L): exact linear branch of s D_2(s)
    a,b=Q(1,100),min(1/(2*length),Q(9,10))
    check(2*sqrt_down(Q(2)) >= (P+2)/10)
    check(b==1/(2*length) and length<=1)
    dL=d2(length,sqrt_up)
    def right(q):
        return q*(d2(length*q,sqrt_down)-dL)/(1-q)+c
    stack=[(a,b,0)]
    count=depth=0
    while stack:
        a,b,i=stack.pop()
        if omega(b)<=right(a):
            count+=1
            depth=max(depth,i)
        else:
            check(i<35)
            t=(a+b)/2
            stack.extend(((a,t,i+1),(t,b,i+1)))
    print('scalar L=%s c=%s: %d rational cells; depth %d'%(length,c,count,depth))

if __name__=='__main__':
    check(Q(93,100)**10<=Q(1,2))
    check(G+Q(7,100)<1)
    prove(Q(4,5),Q(0))
    prove(Q(1),Q(7,100))
    # Rectangular test p=13.1 and v=2/25, using (1-v)^.1 <= 1-.1v.
    v=Q(2,25)
    h_low=G*(1-v)/v*(1-(1-v)**13*(1-v/10))
    check((h_low+4)**3>108/v)
    print('p=131/10 strict rectangular violation at v=2/25')
    # An exact obstruction to the raw three-cycle inequality (5).
    def phi(q):return Q(12,13)*(1-q)*(1-(1-q)**13)
    costs=[64-12*phi(Q(1,4)),Q(73),73-5*phi(Q(4,5))]
    gap=sum(costs)-3*67
    check(gap==Q(-8892732952970283,266240000000000000))
    print('unscaled three-cycle raw gap:',gap)
