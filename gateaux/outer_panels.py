"""16 corner bounds for two-group cancellation. Standard library, integer arithmetic."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, prod, isqrt
import sys
import json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from alternating import (M,T,D,REST,ERR,gram,decimal,dot,bernstein,
                       cubic_rows,fitted_numerator,require)

require(M==128 and D==10**38 and ERR*D<T)
NODES=list(range(0,129,2))
K=9
DESIGN=range(K)
CELLS=range(M)
RANGE=(5,15,32)
SCALE=10**11


def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c


def add(a,b):
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
            for i in range(max(len(a),len(b)))]


def cheb(c):
    # Return 64^5 sum c_k T_k(t/64 - 1) in powers of t.
    require(len(c)==6 and all(type(x)==int for x in c))
    p=[[1],[-64,1]]
    for _ in range(2,6):
        p.append(add(mul([-128,2],p[-1]),[-4096*x for x in p[-2]]))
    a=[0]*6
    for i,z in enumerate(c):
        a=add(a,[z*x*64**(5-i) for x in p[i]])
    require(min(dot(row,a) for j in CELLS for row in bernstein(j,6))>0)
    return a


def corners(reverse):
    # Each corner activates the k largest roots at their upper endpoints.
    u,v=([128,-1],[0,1]) if reverse else ([0,1],[128,-1])
    out=[]
    for k in range(4):
        p=[1]
        for i,a in enumerate(RANGE):
            factor=mul([128-a],u)
            if i>=3-k:
                factor=add(factor,mul([-a],v))
            p=mul(p,factor)
        out.append(p)
    return out


CELLMAP=[bernstein(i,K) for i in CELLS]
CONTROL=[[(j,k-j,comb(K-1,j)*comb(3,k-j)) for j in range(max(0,k-3),min(k,K-1)+1)]
         for k in range(K+3)]


def bound_rows(q,w,G):
    require(len(w)==len(NODES) and all(type(a)==int and a>0 for a in w))
    P=fitted_numerator(K,NODES,q,w)
    inner=[[dot(p,[row[i] for i in NODES]) for row in G] for p in P]
    B=[[dot(p,[row[i] for i in NODES]) for row in inner] for p in P]
    lengths=[sum(map(abs,p)) for p in P]
    for i in CELLS:
        r=max(0,min(125,i-1))
        lag=cubic_rows(i-r)
        b=CELLMAP[i]
        c=[dot(row,q) for row in b]
        # Gram on just the nine P-coefficients and the four local v values.
        A=[B[j]+inner[j][r:r+4] for j in DESIGN]
        A.extend([[row[h] for row in inner]+G[h][r:r+4] for h in range(r,r+4)])
        for terms in CONTROL:
            den=0
            u=[0]*(K+4)
            for j,h,weight in terms:
                den+=18*weight*c[j]
                for k,x in enumerate(b[j]):
                    u[k]-=18*weight*x
                for k,x in enumerate(lag[h]):
                    u[K+k]+=weight*c[j]*x
            energy=sum(x*sum(a*y for a,y in zip(row,u)) for x,row in zip(u,A))
            norm1=sum(a*abs(x) for a,x in zip(lengths,u))+sum(map(abs,u[K:]))
            yield den,energy+2*norm1**2


def certify():
    profile,w=json.loads((HERE/"outer_panels.json").read_text("ascii"))
    require(len(profile)==8 and len(w)==3 and all(len(z)==16 for z in w))
    d=[cheb(c) for c in profile]
    L,R=corners(False),corners(True)
    G=[[gram(i,j)*D//T for j in range(M+1)] for i in range(M+1)]
    high=0
    count=0
    for k,(i,j) in enumerate(product(range(4),repeat=2)):
        A=mul(R[j],d[i])
        B=mul(L[i],d[4+j])
        C=add(A,B)
        streams=[bound_rows(q,u[k],G) for q,u in zip((A,B,C),w)]
        worst=0
        for values in zip(*streams,strict=True):
            den=values[2][0]
            require(den>0 and den==values[0][0]+values[1][0])
            ratio=sum(isqrt((SCALE**2*y)//(D*den**2))+1 for x,y in values)
            rest=sum(abs(x) for x,y in values)*REST.numerator*SCALE//(REST.denominator*den)+1
            worst=max(worst,ratio+rest)
            count+=1
        print("Corner",i,j,"upper:",decimal(F(worst,SCALE),True),flush=True)
        high=max(high,worst)
    require(count==16*M*(K+3))
    print("Total triples:",count,"Maximum:",decimal(F(high,SCALE),True))
    require(high*1000<SCALE)


if __name__=="__main__":
    certify()
