"""Rational certificate for the eight-site squared grouping cost, Python 3.10+."""
from fractions import Fraction as Q
from pathlib import Path
from math import isqrt, comb
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from weighted_angles import read, coordinates, scalar_kernel, secants, angular, require, coeff, blend
from verify_anchors import inverse
from eight_sites_rank_nine import alternate
from verify_sleeves import check
from spectral import (P,Z,K,D,M,R,F,U,dot,sample,axis_vectors,REST,CONTROLS,SCALE)

def anchors():
    y,H=read('rank_nine_operators')[1]
    points=coordinates(read("anchor_operators")["axes"])
    require(angular(y,H,points,1245)[0]<=91600)
    require(y[4]<=-9*10**11 and y[124]>=9*10**11)
    require(y[24]>=-8*10**11 and y[51]<=8*10**11)
    E=inverse(1245,H)
    G=scalar_kernel(E,points)
    ro=secants(G)
    shift=(1245**2*10**6)//30**2+1
    T=[[v+shift*(i==j) for j,v in enumerate(row)] for i,row in enumerate(G)]
    alternate(T,ro,4,24,51,4)
    return y

def multipliers(y,i,m,beta):
    q=[blend(y,r)-18*10**11*m for r in coeff(i)]
    area=(18*10**12)**2
    for k in range(12):
        tail=sum(comb(3,a)*comb(3,b)*comb(5,k-a-b)*q[a]*q[b]
                 for a in range(4) for b in range(4) if 0<=k-a-b<=5)
        yield 1+Q(beta*tail,area*comb(11,k))

def moment(g,y):
    x=g['nodes']
    require(x==[i*K for i in range(M+1)])
    require(g['count']==8 and len(g['axes'])==7)
    require(all(len(a)==len(x) and all(type(i)==int for i in a) for a in g['axes']))
    W=g['w']
    require(len(W)==8 and W[0]==P and all(type(v)==int and 0<v<=P-7 for v in W[1:]))
    require(all(a>=b for a,b in zip(W,W[1:])))
    h=Q(g['h'],F)
    m,beta=g['target']
    require(type(m)==int and type(beta)==int and beta in (0,1) and h>REST)
    raw=[[sample(i,j) for j in x] for i in x]
    V=axis_vectors(g['axes'],raw)
    scale=[P-u-7 for u in W[1:]]
    b=[[dot(row,z)//Z for z in V] for row in raw]
    require(all(abs(v)<2*D for row in b for v in row))
    inner={}
    for i in range(M+1):
        for j in range(max(0,i-R+1),i+1):
            val=raw[i][j]-sum(k*u*v for k,u,v in zip(scale,b[i],b[j]))//(P*D)
            inner[i,j]=inner[j,i]=val
    limit=(h-REST)**2*D*SCALE**2
    for k in range(M):
        ini=min(max(0,k-R//2+1),M-R+1)
        lines=[[inner[ini+i,ini+j] for j in range(R)] for i in range(R)]
        for row,weight in zip(CONTROLS[k-ini],multipliers(y,k,m,beta),strict=True):
            hi=dot(row,[dot(row,v) for v in lines])+U*sum(map(abs,row))**2
            require(hi<=weight*limit)
    print('Moment',m,beta,'verified',flush=True)
    # Lower bound on the squared sum of square roots of w3..w8.
    tail=Q(sum(isqrt(v*10**10) for v in W[2:])**2,10**30)
    return (Q(m,10),beta,Q(W[1],P),tail,h*h)

def windows(y):
    old,data=read('variance_moments')
    for g,spans in zip(old,[[[4,128]],[[0,124]],[[0,24],[51,128]]],strict=True):
        require(g['slices']==spans and check(g)>=470000)
    return [moment(g,y) for g in data]

def root(x):
    return Q(isqrt((x.numerator*10**24)//x.denominator),10**12)

def scalar(rows):
    target=470**2
    nu,eps,penalty=Q(1245,1000),Q(96,10**6),30
    zero=Q(0)
    todo=[(zero,Q(1,431),Q(-1),Q(1),zero,Q(1),0)]
    count=deep=0
    while todo:
        l,r,a,b,x,y,d=todo.pop()
        count+=1
        deep=max(d,deep)
        # Boxes for z=1/R, m and X/target.
        W=l*l/(1-(431*l)**2)
        V=zero
        for m,k,w,u,h in rows:
            if (1-y)**2*w>=y*y*u:
                extra=w/y+u/(1-y)
            elif (1-x)**2*w<=x*x*u:
                extra=w/x+u/(1-x)
            else:
                extra=w+u+2*root(w*u)
            low=(W+extra/target)/h-1
            if not k and low>0:
                V=Q(2)
                break
            if k:
                V=max(V,low-max((a-m)**2,(b-m)**2))
        if V>1:continue
        if V>0:
            m=max(abs(a),abs(b))
            delta=1-root(max(zero,1-target*r*r))
            X=target*y
            # Move the residual term to the left, using an upper square root.
            f=V-(1+m)*delta-eps*(root(X*V)+Q(1,10**12))
            if f>0 and f*f>r*r*(nu**2*X*V+penalty**2*(3+2*m+3*m*m)):continue
        if d>=48:
            print('unresolved',list(map(float,(l,r,a,b,x,y,V))))
            raise ArithmeticError
        side=d%3
        s,t=((l,r),(a,b),(x,y))[side]
        h=(s+t)/2
        pair=[l,r,a,b,x,y,d+1]
        for j in range(2):
            child=pair.copy()
            child[2*side+j]=h
            todo.append(child)
    print('All',count,'scalar boxes passed; max depth',deep)
    print('Eight-site squared difference <= 1/470^2')

if __name__=='__main__':
    scalar(windows(anchors()))
