"""Exact verification of the squared spherical kernel and its type-6.22 potential."""
from fractions import Fraction as F
from math import factorial, lcm
import json

N = 100
A = F(311,100)
J5 = F(13,1000)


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


def kernel():
    # W(t)=sum_k (-1)^k t^(2k)/(2^k k! 13*15*...*(11+2k)), S(u)=W(A sqrt(u))^2.
    require(A*A<13,'coefficient envelope')
    w=[F(1)]
    for k in range(1,N+1):
        w.append(-w[-1]*A*A/(2*k*(11+2*k)))
    return mul(w,w)[:N+1]


def certify_tail(j):
    # Bound the trigonometric representation by Cauchy-Schwarz; for u>=6
    # all coefficients of the cleared margin after u=v+6 are positive.
    c=[0,15,0,-420,0,945]
    d=[-1,0,105,0,-945]
    e=mul(c,c)
    for i,v in enumerate(mul(d,d)):
        e[i]+=v
    require(e[1::2]==[0]*5,'odd terms')
    E=e[::2]
    g=[v*A**(10-2*i) for i,v in enumerate(E)][::-1]
    safe=j[:]
    safe[-1]+=F(1,10**40)
    f=[-10395**2*v for v in mul(mul(g,safe),[9,-6,1])]
    f[-2]-=7*A**22
    f[-1]+=2*A**22
    require(min(shift(f,6))>0,'infinite tail')
    return E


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
    p=[J5]
    for c,x in zip(coeff[::-1],nodes[::-1]):
        p=mul(p,[-x,1])
        p[0]+=c
    require(sum(map(abs,p))<4,'coefficient norm')
    require(min(coeff)>F(1,20),'positive Newton coefficients')
    return p


def verify():
    # Independent margin checks for the analytic error estimates.
    require(2*6**(N-4)*10**60 < factorial(N-4),'Taylor error')
    require(32*7**5*6**7*(4*10**8*500+64)<10**34,'derivative bound')
    s=kernel()
    j=hermite(s)
    envelope=certify_tail(j)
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
        ('P-(16-u)',tail,d,4,6,1),
    ]
    certified={k:positive(num,den,a,b,k,q) for k,num,den,a,b,q in tests}
    return {'N':N,'A':str(A),'J5':str(J5),'intervals':certified,'margin':'1/1000000',
            'tail_envelope':envelope,'upper_bound_inclusive':str(A)}

if __name__=='__main__':
    print(json.dumps(verify(),indent=2))
