"""Verifies a rational specification of a finite correction to the cosine carrier.
Uses Python integers and intervals only. No optimizer or external package needed.
"""
from pathlib import Path
from fractions import Fraction as F
from math import factorial, comb
import sys,json
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from lower import Ball, PI, S, trig, check

d=F(7,2)
b=F(25,2)
N=500
unit=10**78


def shift(p,t):
    """p(t+x); works for both integers and outward intervals."""
    q=list(p)
    for k in range(len(q)-1,-1,-1):
        for j in range(k,len(q)-1):
            q[j]=q[j]+t*q[j+1]
    return q


def mul(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            r[i+j]=r[i+j]+x*y
    return r


def quotient(p,a):
    """Polynomial quotient of p by (x-a), remainder NOT retained."""
    q=list(p)
    for j in range(len(q)-1,1,-1):
        q[j-1]=q[j-1]+a*q[j]
    return q[1:]


def monic(roots):
    p=[Ball(1)]
    for t in roots:
        p=mul(p,[-Ball(t),Ball(1)])
    return p


def arm(h,k,c,ys,U):
    Rnodes=[h*j*j for j in [1,2,3,5]]
    R=lambda x:(x-h)*(x-4*h)*(x-9*h)*(x-25*h)
    W=lambda x:x*((x-1)*(x-2)*(x-3))**2
    poles={F(0):(Ball((c*d-b)*R(0)/36),0)}
    for j in (F(1),F(2),F(3)):
        s,f=trig(j/h)
        e=s*j/R(j)
        de=(f/s-1)/(2*j)+1/j
        for i in [1,2,3]:
            if i!=j:
                e=e*(j-i)**2
                de=de+2/(j-i)
        for x in Rnodes:
            de=de-1/(j-x)
        bj=(j*(7-j)-b-c*(j-d)*f)/e
        baseprime=c*(f-(j-d)*(PI*PI/h)*s/2)
        aj=(7-2*j-baseprime)/e-bj*de
        poles[j]=(aj,bj)
    for m,y in enumerate(ys,6):
        u=h*m*m
        a=2*(-1)**m*u*R(u)*(u-d)*(y-(-1)**m*c)/W(u)
        poles[u]=(Ball(a),0)
    poles[16*h]=(-sum(a for a,_ in poles.values()),0)
    roots=list(poles)+[1,2,3]
    check(len(roots)==k+3,'number of poles')
    M=monic([x/U for x in roots])
    A=[Ball(0)]*(k+3)
    for x,(a,beta) in poles.items():
        Q=quotient(M,Ball(x/U))
        for i,w in enumerate(Q):
            A[i]+=U**2*a*w
        if x in [1,2,3]:
            for i,w in enumerate(quotient(Q,Ball(x/U))):
                A[i]+=U*beta*w
    check(A[-1].l<=0<=A[-1].r,'vanishing simple-residue sum')
    return A[:-1]


def tail(A,roots,U,c,L):
    D=monic(roots)
    P=mul(mul(D,D),[0,d*d,-2*d*U,U*U])
    p=[t*L*(1-c*c) for t in P]
    for i,w in enumerate(mul(A,A)):
        p[i]-=w
    check(all(v.l>0 for v in shift(p,1)),'infinite tail')
    return len(p)


def proxy(A,roots,U,c,L):
    """Outward enclosure in coefficient norm; v=u/U."""
    check(L.r<S*36000,'series range')
    cos=[Ball(1)]
    for i in range(1,N+1):
        cos.append(-cos[-1]*L/(2*i*(2*i-1)))
    sinc=[a/(2*i+1) for i,a in enumerate(cos)]
    for x in roots:
        sinc=quotient(sinc,Ball(x))
    co=mul(cos,[-d*c,U*c])
    co[0]+=b
    for i,v in enumerate(mul(sinc,A)):
        co[i]+=v
    check(sum(a.radius_bound() for a in A)<10**35,'numerator norm')
    # For every Taylor monomial v^j, K successive synthetic divisions
    # give a coefficient l1 norm at most j^K, by |root|<=1.
    k=len(roots)
    check(k<=42 and 4<U<=1500 and N==500,'error regime')
    check(2*36000*(N+2)**(k+5)<(2*N+4)*(2*N+3)*(N+1)**(k+5),'tail ratio')
    check(2*(N+1)**(k+5)*36000**(N+1)*10**100<factorial(2*N+2),'weighted tail')
    mid=[x.l*unit//S for x in co]
    check(sum((z.r*unit-y*S) for z,y in zip(co,mid))*10**62<S*unit,'interval rounding')
    return mid


def bernstein(p):
    n=len(p)-1
    h=shift(p[::-1],1)[::-1]
    return [t//comb(n,i) for i,t in enumerate(h)]


def positive(p,lo=F(0),hi=F(1),label='global'):
    """de Casteljau with lower integer endpoints: floor-midpoints never overstate positivity."""
    def check_range(q,l,r,depth):
        if r<=lo or l>=hi:
            return 0
        if min(q)>0:
            return 1
        if depth>=21:
            raise ValueError((label,float(l),float(r),min(q)))
        left,right=[],[]
        while q:
            left.append(q[0]);right.append(q[-1])
            q=[(a+b)>>1 for a,b in zip(q,q[1:])]
        m=(l+r)/2
        return check_range(left,l,m,depth+1)+check_range(right[::-1],m,r,depth+1)
    return check_range(bernstein(p),F(0),F(1),0)


def local(p,U):
    """Integer coefficients in the unscaled variable u on [0,4]."""
    den=10**108
    z=[int((F(t*den,unit)/U**i).__floor__()) for i,t in enumerate(p[:66])]
    y=z+[0]*(len(p)-len(z))
    mag=sum(abs(F(t,unit)/U**i-F(w,den))*4**i for i,(t,w) in enumerate(zip(p,y)))
    check(mag*10**47<1,'local truncation')
    dp=[i*z[i] for i in range(1,len(z))]
    ll=dp[:];ll[0]+=den
    hh=[-v for v in dp];hh[0]+=7*den
    ht=[-v for v in z];ht[0]+=9*den;ht[1]+=den
    ht=quotient(quotient(ht,3),3)
    g=[a-v for a,v in zip(shift(z,1),z)]
    g[0]-=6*den;g[1]+=2*den
    for root in [0,1,1,2,2]:
        g=quotient(g,root)
    result={}
    for name,w,end in [('pprime+1',ll,4),('7-pprime',hh,4),('pprime',dp,1),
                       ('headroom',ht,4),('adjacent',g,3)]:
        x=[t*end**i for i,t in enumerate(w)]
        x[0]-=den//10**16
        result[name]=positive(x,label=name)
    return result


def verify(path):
    data=json.loads(path.read_bytes())
    h=F(data['h'])
    k=data['K']
    c=F(data['carrier'])
    ys=list(map(F,data['keys_6_onwards']))
    check(len(ys)==k-5 and abs(c)<1 and 16*h>4,'carrier data')
    check(PI.l**2>4*h*S*S*F('3.07467787944')**2 and
          PI.r**2<4*h*S*S*F('3.07467787945')**2,'normalization')
    U=2*k*k*h
    L=PI*PI*(U/h)
    roots=[h*i*i/U for i in range(1,k+1)]
    A=arm(h,k,c,ys,U)
    tail_length=tail(A,roots,U,c,L)
    p=proxy(A,roots,U,c,L)
    blocks=local(p,U)
    check(unit%U.denominator==0,'linear term exact')
    lo=p[:];lo[0]-=16*unit+unit//10**16;lo[1]+=int(U*unit)
    hi=[-x for x in p];hi[0]+=9*unit-unit//10**16;hi[1]+=int(U*unit)
    blocks['tail_low']=positive(lo,4/U,label='tail_low')
    blocks['tail_high']=positive(hi,4/U,label='tail_high')
    return {'h':str(h),'K':k,'U':str(U),'tail_positive_coefficients':tail_length,
            'subintervals':blocks,'upper_bound':'kappa < 3.07467787945'}


if __name__=='__main__':
    print(json.dumps(verify(ROOT/'carrier.json'),indent=2))
