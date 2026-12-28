"""Rational scalar checks for moving-center inequalities. Python 3.10+."""
from fractions import Fraction as Q

A=Q(234306,100000)**2
E=Q(617,1000)**2
ALPHA=Q(52,100)
ZMIN=Q(17,10)

def require(ok):
    if not ok:
        raise ArithmeticError("rational test failed")

def out(v):
    return str(v*10**9//1) + '/10^9'

def bound():
    x=1/(4/E-1)
    # theta'(x) has numerator (24-8*x)/63 for the chosen envelope.
    theta=(Q(3,7)+x)*(1+Q(5,9)*x)/(1+x)**2
    require(0<x<1 and theta<Q(4,7))
    w=E/ZMIN**2
    a=1/(w/Q(3,7)+(1-w)/(1-theta))
    require(Q(4,7)>ALPHA and a>ALPHA)
    print('Rank nine: a >=',out(a))

def check(label,z,h,eta,D,alpha=ALPHA):
    lower=2*(z+h)-eta*(z+h)**2-Q(D)/(1+eta)
    require(z>=ZMIN and lower-h*h>4 and 8>A)
    if eta:
        require((A-1)/2<Q(2245,1000) and eta*(Q(2245,1000)+h)<1)
    p0=lower*(lower-A)
    p1=h*h*(A-2*lower)+z*z*(lower-A)
    p2=h**4+z*z*(alpha*A-h*h)
    require(p2>0 and 4*p0*p2>p1*p1)
    print(label,'Z =',z,'h =',h,'F floor >=',out(lower-h*h),
          'quadratic >=',out(p0-p1*p1/(4*p2)))

if __name__=='__main__':
    bound()
    check('P0',Q(1835,1000),Q(134,100),Q(6,1000),Q(195,1000))
    check('P>=P0',Q(1884,1000),Q(136,100),0,E)
    check('Identity, <=9',Q(1737,1000),Q(131,100),0,0)
