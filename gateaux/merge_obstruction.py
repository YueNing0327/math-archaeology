"""The cost of a two-way merge in the unit Gateaux model.
Python 3.10+, exact rational and outward-rounded interval arithmetic only.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import factorial
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from orthogonal_obstruction import (S, between, box, dot, mv, quad, general_inverse, require)

D=2*10**6
Y=tuple(2*i for i in (1000000,1069755,1197488,1341082,1492561,1649389,
                      1802727,1934410,2000000))
ANCHORS=tuple(D+i*D//128 for i in (0,8,24,43,63,84,103,120,128))
N=48
FAC=[factorial(i) for i in range(N+1)]
ERR=Q(1,10**54)
require(S==10**62 and Q(N*N,S)+Q(72,FAC[N-1])<ERR)
ZERO=box(0)
CORE=tuple(range(2,7))


@lru_cache(None)
def kernel(x,y,kind=0):
    a=2*D
    value=0
    for i in range(1,N+1):
        for j in range(1,N+1):
            t=i*x-j*y
            v=a*a+t*t
            if kind==0:
                top,bot=a*a,v
            elif kind==1:  # x derivative
                top,bot=-2*a*a*i*D*t,v*v
            elif kind==2:  # xx derivative
                top,bot=2*a*a*i*i*D*D*(3*t*t-a*a),v**3
            elif kind==3:  # xy derivative
                top,bot=2*a*a*i*j*D*D*(a*a-3*t*t),v**3
            else:
                raise ValueError(kind)
            value+=S*top//(bot*FAC[i]*FAC[j])
    return Q(value,S)


def restrict(A,I):
    return [[A[i][j] for j in I] for i in I]


def take(a,I):
    return [a[i] for i in I]


def plus(a,b):
    return [x+y for x,y in zip(a,b)]


def minus(a,b):
    return [x-y for x,y in zip(a,b)]


def scale(a,v):
    return [a*x for x in v]


def norm(H,y):
    return quad(H,y).root()


def table(x):
    """Rows are sorted: +,-,+,-,+,-,+, any number of negatives, +."""
    require(list(x)==sorted(set(x)) and D<=x[0]<x[-1]<=2*D)
    n=len(x)
    s=[1,-1,1,-1,1,-1,1]+[-1]*(n-8)+[1]
    H=[[u*v*kernel(a,b) for b,v in zip(x,s)] for a,u in zip(x,s)]
    T=[[u*kernel(a,b) for b,u in zip(x,s)] for a in ANCHORS]
    W=[plus(a,b) for a,b in zip(T,T[1:])]
    return H,[[between(t,ERR) for t in r] for r in H],T,W


def w_zero(W):
    # For ten sites, impose equal masses on both daughters in addition to W-nullity.
    K=W+([[Q(0)]*7+[Q(1),Q(-1),Q(0)]] if len(W[0])==10 else [])
    K=K+[[Q(1)]*len(W[0])]
    p=[row[-1] for row in general_inverse(K,2*ERR)]
    require(min(x.lo for x in p)>S//20)
    require(sum(p).lo<=S<=sum(p).hi)
    return p


def projected(T,W,p,hidden):
    K=[[kernel(i,j) for j in ANCHORS] for i in ANCHORS]
    invP=general_inverse(K,ERR)
    y=[dot(p,[between(t,ERR) for t in r]) for r in T]
    proj=quad(invP,y).root()
    require(proj.lo>Q(5,10000)*S)
    if hidden:
        return ZERO,proj
    L=[plus(a,b) for a,b in zip(K,K[1:])]
    invW=general_inverse([plus(r[:-1],r[1:]) for r in L],4*ERR)
    z=[dot(p,[between(t,2*ERR) for t in r]) for r in W]
    return quad(invW,z).root(),proj


def optimal(G,H,p):
    """Primal groups and a common supporting vector of prices."""
    n=len(H)
    wings=range(7,n-1)
    invT=general_inverse(restrict(G,CORE),ERR)
    def proj(y):
        return [ZERO]*2+mv(invT,take(mv(H,y),CORE))+[ZERO]*(n-7)
    def orth(y):
        return minus(y,proj(y))
    def unit(i):
        return [box(int(i==j)) for j in range(n)]
    a=orth(p[:2]+[ZERO]*(n-2))
    A=norm(H,a)
    b=orth(unit(n-1))
    ell=norm(H,b)
    e=scale(1/ell,b)
    d=[];z=[];v=[]
    for j in wings:
        x=orth(unit(j))
        d.append(dot(e,mv(H,x)))
        v.append(minus(x,scale(d[-1],e)))
        z.append(norm(H,v[-1]))
    b0=p[-1]*ell+dot(take(p,wings),d)
    z0=dot(take(p,wings),z)
    B=(b0*b0+z0*z0).root()
    common=proj(p)
    C=(quad(H,common)+(A+B)*(A+B)).root()
    left=plus(a,scale(A/(A+B),common))
    groups=[left]
    faces=[tuple(range(7))]
    for k,j in enumerate(wings):
        factor=p[j]*z[k]/z0
        y=plus(scale(p[j],v[k]),scale(b0*factor,e))
        groups.append(plus(y,scale(B*factor/(A+B),common)))
        faces.append(CORE+(j,n-1))
    for y,J in zip(groups,faces):
        require(min(t.lo for t in take(y,J))>0)
        require(all(y[i].lo<=0<=y[i].hi for i in range(n) if i not in J))
    for j in range(n):
        x=sum(y[j] for y in groups)-p[j]
        require(x.lo<=0<=x.hi)
    # All group directions agree on shared coordinates; directions of right
    # groups also agree on site n. The contact equalities hold analytically.
    directions=[scale(1/norm(H,y),y) for y in groups]
    beta=[None]*n
    for f,J in zip(directions,faces):
        r=mv(H,f)
        for j in J:
            beta[j]=r[j]
    u=dot(p,beta)-C
    require(u.lo<=0<=u.hi)
    high=0
    for J in combinations(range(n),7):
        if J in faces:continue
        inv=general_inverse(restrict(G,J),ERR)
        high=max(high,quad(inv,take(beta,J)).hi)
    require(high<S*99//100)
    return C,norm(H,p),directions[-1],1-Q(high,S)


def verify_old_and_pair(h,hidden=True):
    require(h>0)
    G,H,T,W=table(Y)
    Y1=Y[:7]+(Y[7]-h,Y[7]+h,Y[8])
    G1,H1,T1,W1=table(Y1)
    if hidden:
        p1=w_zero(W1)
        p=p1[:7]+[p1[7]+p1[8]]+[p1[9]]
    else:
        p=w_zero(W)
        p1=p[:7]+[p[7]/2,p[7]/2,p[8]]
    C,B,_,u=optimal(G,H,p)
    C1,B1,_,u1=optimal(G1,H1,p1)
    w,t=projected(T,W,p,not hidden)
    w1,t1=projected(T1,W1,p1,hidden)
    print('Displacement',Q(h,D),'W-null on',10 if hidden else 9,'sites')
    print('Noncontact slack lower x 1e-10:',u*10**10//1,u1*10**10//1)
    require(all(v.lo*10**12//S==v.hi*10**12//S for v in p1))
    print('Mass lower numerators on ten sites at denominator 1e12:',
          [v.lo*10**12//S for v in p1])
    for name,x in [('Nine true loss',C-B),('Ten true loss',C1-B1),
                   ('Gain after splitting',C1-B1-C+B),('Nine W gap',C-w),
                   ('Ten W gap',C1-w1),('Ten P norm',t1)]:
        x.print(name,17)
    require((C1-B1-C+B).lo>Q(753541430786,10**17)*S if hidden else (C1-B1-C+B).lo>0)
    if hidden:require((C-w).hi<S//1000 and (C1-w1).lo>S//1000)


def curvature():
    G,H,T,W=table(Y)
    p=w_zero(W)
    C,B,f,slack=optimal(G,H,p)
    inverse_full=general_inverse(G,ERR)
    require(sum(map(sum,inverse_full)).hi*9<25000000*S)
    require(p[7].lo>Q(112,1000)*S)
    radius=Q(5,10**6)
    floor=Q(112,1000)*(Q(299,2000)-Q(46,3)*radius)-Q(49,8)*radius**2/Q(6,10000)
    require(floor>Q(167,10000))
    require(4*radius<Q(4,100)*Q(6,10000))
    g=scale(1/B,p)
    i=7
    def row(kind):
        return [between((-1)**(i+j)*kernel(Y[i],y,kind),ERR) for j,y in enumerate(Y)]
    J=tuple(range(2,9))
    invR=general_inverse(restrict(G,J),ERR)
    rem=between(kernel(Y[i],Y[i],3),ERR)-quad(invR,take(row(1),J))
    linear=dot(row(2),minus(f,g))
    correction=f[i]*rem
    K=p[i]*(linear+correction)/2
    linear.print('Frozen-contact curvature',17)
    correction.print('Direction correction',17)
    K.print('Centred gain / variance, limit',17)
    require(slack>Q(8,100) and linear.lo>Q(299,1000)*S and K.lo>Q(1789,10**5)*S)


if __name__=='__main__':
    verify_old_and_pair(40000)
    verify_old_and_pair(20000,False)
    curvature()
