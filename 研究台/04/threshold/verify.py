"""Exact integer/rational verification of the explicit type-9 certificate in Bounds.md."""
from fractions import Fraction as F
from math import comb, factorial, lcm
import json

N = 150
A = F(9,14)


def require(claim, reason):
    if not claim:
        raise ArithmeticError(reason)


def evaluate(p, x):
    v = 0
    for t in p[::-1]:
        v = v*x+t
    return v


def mul(p,q):
    r = [0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            r[i+j] += x*y
    return r


def derivative(p):
    return [i*p[i] for i in range(1,len(p))]


def basis_coefficients(p):
    scale = lcm(*(c.denominator for c in p))
    return [int(c*scale) for c in p],scale


def shift(p,t):
    """p(t+x)."""
    q = list(p)
    for k in range(len(q)-1,-1,-1):
        for j in range(k,len(q)-1):
            q[j] += t*q[j+1]
    return q


def divide(p, x):
    """Exact division by u-x."""
    q = list(p)
    for i in range(len(q)-1,0,-1):
        q[i-1] += x*q[i]
    require(q[0]==0,'missing prescribed zero')
    return q[1:]


def bernstein(p, left, q):
    """Sign test on [left/q,(left+1)/q]. No numerical evaluation at grid nodes."""
    n=len(p)-1
    local=shift([c*q**(n-j) for j,c in enumerate(p)],left)
    # multiply by (1+v)^n after replacing the local variable by v/(1+v).
    b=shift(local[::-1],1)[::-1]
    return all(t>0 for t in b)


def positive(p,den,lo,hi,name, q=1):
    # Prove p/den > 1/10^6.
    t=[10**6*c for c in p]
    t[0]-=den
    for j in range(lo*q,hi*q):
        require(bernstein(t,j,q),f'{name}: {j}/{q} to {j+1}/{q}')
    return (hi-lo)*q


def sinc_power():
    # S = sinc(A sqrt(u))^14. Use the binomial expansion in exp(+-i A sqrt(u)).
    s=[]
    for k in range(N+1):
        h=2*k+14
        term=sum((-1)**i*comb(14,i)*(14-2*i)**h for i in range(15))
        s.append((-1)**k*A**(2*k)*F(term,2**14*factorial(h)))
        require(0 < (-1)**k*s[-1] <= F(1,factorial(k)),'coefficient envelope')
    require(s[0]==1,'constant term')
    return s


def hermite(s):
    # Interpolate 1/S with values at 0,1,2 and derivatives at 1,2.
    nodes=[0,1,1,2,2]
    for x in nodes:
        require(evaluate(s,x)>F(1,10) and abs(evaluate(derivative(s),x))<2,'reciprocal stability')
    row=[1/evaluate(s,x) for x in nodes]
    coeff=[]
    for i in range(5):
        coeff.append(row[0])
        row=[(b-a)/(y-x) if y!=x else -evaluate(derivative(s),x)*a*a
             for x,y,a,b in zip(nodes,nodes[i+1:],row,row[1:])]
    # Fix the degree-five coefficient, independent of S.
    p=[F(7,200)]
    for c,x in zip(coeff[::-1],nodes[::-1]):
        p=mul(p,[-x,1])
        p[0]+=c
    require(sum(map(abs,p))<4,'coefficient norm')
    require(min(coeff)>F(1,10),'positive Newton coefficients')
    return p


def verify():
    # Independent margin checks for the analytic error estimates.
    require(2*20**146*10**60 < factorial(146),'Taylor error')
    require(32*7**5*20**7*(4*10**8*5*10**8+64)<10**34,'derivative bound')
    x=F(14,3)
    b=(x-4)**2/(x*(x-1)*(x-2)*(x-3))**2
    require(4*(2*F(13916,10000))**14<factorial(14)*b,'lower bound')
    require(180*4**14<factorial(14),'bootstrap')
    s=sinc_power()
    j=hermite(s)
    require(sum(abs(v)*F(20)**(i-5) for i,v in enumerate(j))+F(1,10**40)
            <33*A**14,'infinite tail')
    sj,ds=basis_coefficients(s)
    jj,dj=basis_coefficients(j)
    d=dj*ds
    p=[-c for c in mul(mul(jj,sj),[9,-6,1])]
    p[0]+=9*d
    p[1]+=d
    dp=derivative(p)
    lo=dp.copy();lo[0]+=d
    hi=[-t for t in dp];hi[0]+=7*d
    tail=p.copy();tail[0]-=16*d;tail[1]+=d
    gap=[y-x for x,y in zip(p,shift(p,1))]
    gap[0]-=6*d;gap[1]+=2*d
    for x in [0,1,1,2,2]:
        gap=divide(gap,x)
    tests=[
        ('J',jj,dj,0,2,1),
        ('Pprime+1',lo,d,0,4,1),
        ('7-Pprime',hi,d,0,4,1),
        ('Pprime',dp,d,0,1,1),
        ('P',p,d,1,4,1),
        ('gap/roots',gap,d,0,3,1),
        ('P-(16-u)',tail,d,4,20,1),
    ]
    certified={k:positive(num,den,a,b,k,q) for k,num,den,a,b,q in tests}
    return {'N':N,'A':str(A),'J5':'7/200','intervals':certified,'margin':'1/1000000',
            'lower_bound_strict':'13916/10000','upper_bound_inclusive':'9/2'}

if __name__=='__main__':
    print(json.dumps(verify(),indent=2))
