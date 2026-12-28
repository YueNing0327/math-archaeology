"""Rational verification of the 8- and 9-point panels for alternating ten.
The JSON proposes Chebyshev coefficients and positive regression weights.
The proof checks the resulting three vector polynomials on each closed cell.
"""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from math import comb,prod,isqrt
import sys
import json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from alternating import (M,T,D,REST,ERR,gram,decimal,dot,bernstein,cubic_rows,require)
from verify_correlation import positive_inverse
from outer_panels import add,mul

require(M==128 and D==10**38 and ERR*D<T)
SCALE=10**11
# (lo, hi, left offsets, right offsets); offsets nearest edge first.
PANELS=[
    [33,110,[14],[32]],
    [33,124,[14],[14]],
    [36,128,[11],[4]],
    [33,128,[3],[4]],
    [18,93,[29],[15]],
    [3,93,[15],[15]],
    [0,90,[3],[12]],
    [0,93,[3],[3]],
    [18,110,[3],[17]],
    [21,110,[12],[17]],
    [18,128,[15,15],[18,18]],
    [4,110,[14,14],[17,17]],
    [0,106,[4,18],[13,13]],
    [0,110,[4,18],[4,17]],
]


def cheb(c,lo,hi):
    # (hi-lo)^6 * sum c_k T_k((2t-hi-lo)/(hi-lo)).
    require(len(c)==7 and all(type(x)==int for x in c))
    w=hi-lo
    p=[[1],[-hi-lo,2]]
    for _ in range(2,7):
        p.append(add(mul([-2*(hi+lo),4],p[-1]),[-w*w*x for x in p[-2]]))
    a=[0]*7
    for i,z in enumerate(c):
        a=add(a,[z*x*w**(6-i) for x in p[i]])
    require(min(dot(row,a) for j in range(lo,hi) for row in bernstein(j,7))>0)
    return a


def corners(lo,hi,left,right,reverse):
    u,v=([hi,-1],[-lo,1]) if reverse else ([-lo,1],[hi,-1])
    roots,other=(right,left) if reverse else (left,right)
    w=hi-lo
    out=[]
    for k in range(len(roots)+1):
        p=[prod(w-a for a in other)]
        for i,a in enumerate(roots):
            factor=mul([w-a],u)
            if i>=len(roots)-k:
                factor=add(factor,mul([-a],v))
            p=mul(p,factor)
        out.append(p)
    return out


def fitted(q,w,nodes):
    # Power coefficients of a trial fit to q(t)v_t of degree <= n-2.
    n=len(q)
    X=[[i**k for k in range(n-1)] for i in nodes]
    V=[dot(t+[i**(n-1)],q) for i,t in zip(nodes,X)]
    A=[[F(sum(a*t[k]*t[j] for t,a in zip(X,w))) for j in range(n-1)]
       for k in range(n-1)]
    inverse=positive_inverse(A)
    P=[[round(a*v*dot(t,row)) for t,a,v in zip(X,w,V)] for row in inverse]
    return P+[[0]*len(nodes)]


def bounds(q,w,G,nodes,controls):
    require(len(w)==len(nodes) and all(type(a)==int and a>0 for a in w))
    n=len(q)
    P=fitted(q,w,nodes)
    inner=[[dot(p,[row[i] for i in nodes]) for row in G] for p in P]
    B=[[dot(p,[row[i] for i in nodes]) for row in inner] for p in P]
    lengths=[sum(map(abs,p)) for p in P]
    for cell,r,lag,b,values in controls:
        c=[dot(row,q) for row in b]
        A=[B[j]+inner[j][r:r+4] for j in range(n)]
        A.extend([[row[h] for row in inner]+G[h][r:r+4] for h in range(r,r+4)])
        for terms,coeff in values:
            u=coeff+[sum(weight*c[j]*lag[h][l] for j,h,weight in terms) for l in range(4)]
            den=18*sum(weight*c[j] for j,h,weight in terms)
            energy=sum(x*sum(a*y for a,y in zip(row,u)) for x,row in zip(u,A))
            norm1=sum(a*abs(x) for a,x in zip(lengths,u))+sum(map(abs,u[n:]))
            yield den,energy+2*norm1**2


def make_controls(lo,hi,n):
    out=[]
    for i in range(lo,hi):
        r=max(0,min(125,i-1))
        b=bernstein(i,n)
        values=[]
        for k in range(n+3):
            terms=[(j,k-j,comb(n-1,j)*comb(3,k-j)) for j in range(max(0,k-3),min(k,n-1)+1)]
            coeff=[-18*sum(weight*b[j][l] for j,h,weight in terms) for l in range(n)]
            values.append((terms,coeff))
        out.append((i,r,cubic_rows(i-r),b,values))
    return out


def panel(G,box,data):
    lo,hi,left,right=box
    nodes,profile,weights=data
    m=len(left)
    n=m+7
    require(m in (1,2) and m==len(right))
    for side in (left,right):
        require(side==sorted(side) and 0<min(side)<=max(side)<hi-lo)
    require(len(profile)==2*(m+1) and len(weights)==3 and
            all(len(z)==(m+1)**2 for z in weights))
    require(sorted(set(nodes))==nodes and lo<=nodes[0]<=nodes[-1]<=hi)
    d=[cheb(c,lo,hi) for c in profile]
    L,R=[corners(lo,hi,left,right,rev) for rev in (False,True)]
    controls=make_controls(lo,hi,n)
    high=count=0
    for k,(i,j) in enumerate(product(range(m+1),repeat=2)):
        A=mul(R[j],d[i])
        B=mul(L[i],d[m+1+j])
        C=add(A,B)
        streams=[bounds(q,u[k],G,nodes,controls) for q,u in zip((A,B,C),weights)]
        for values in zip(*streams,strict=True):
            den=values[2][0]
            require(den>0 and den==values[0][0]+values[1][0])
            ratio=sum(isqrt((SCALE**2*y)//(D*den**2))+1 for x,y in values)
            rest=sum(abs(x) for x,y in values)*REST.numerator*SCALE//(REST.denominator*den)+1
            high=max(high,ratio+rest)
            count+=1
    require(count==(m+1)**2*(hi-lo)*(n+3))
    print(box,"triples",count,"upper",decimal(F(high,SCALE),True),flush=True)
    return high


if __name__=="__main__":
    data=json.loads((HERE/"eight_nine_panels.json").read_text("ascii"))
    G=[[gram(i,j)*D//T for j in range(M+1)] for i in range(M+1)]
    high=max(panel(G,box,row) for box,row in zip(PANELS,data,strict=True))
    print("Largest upper:",decimal(F(high,SCALE),True))
    require(high*1000<SCALE)
