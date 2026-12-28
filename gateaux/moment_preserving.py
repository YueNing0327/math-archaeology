"""Exact certificate for conditional unbiased sparsification (finite rational data).
A row of ones is implicit. A floating search can suggest w, never certify it.
"""
from fractions import Fraction as F
from math import sqrt
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify_correlation import require

def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))

def subtract(G,v,gain):
    return [[a-gain*b*c for a,c in zip(row,v)] for row,b in zip(G,v)]

def residual(p,rows):
    G=[[a*int(i==j) for i in range(len(p))] for j,a in enumerate(p)]
    d=len(p)
    for row in rows:
        y=[dot(row,h) for h in G]
        norm=dot(y,row)
        if norm:
            require(norm>0)
            G=subtract(G,y,1/norm)
            d-=1
    return G,d

def positive(G):
    while G:
        d=G[0][0]
        require(d>=0)
        if d:G=subtract(G,G[0],1/d)
        else:require(not any(G[0]))
        G=[row[1:] for row in G[1:]]

def centered(p,G,w):
    # Candidate weights w may be arbitrary positive rationals on movable rows.
    I=range(len(p))
    w=[F(w[i]) if G[i][i] else F(0) for i in I]
    live=[i for i in I if G[i][i]]
    require(all(w[i]>0 for i in live))
    h=dot(p,[t*t for t in w])
    b=[dot(v,w)/h for v in G]
    kernels=[]
    for i in live:
        v=[G[j][i]/p[i]-b[j]*w[i] for j in I]
        g=max(x/s for x,s in zip(v,p))
        if not g:return None
        require(g>0)
        q=[s-x/g for x,s in zip(v,p)]
        kernels.append((p[i]*w[i]*g,q,w[i]/g))
    total=sum(t for t,q,h in kernels)
    return max(h for t,q,h in kernels)/total,[(t/total,q) for t,q,h in kernels]


def propose(p,G,d):
    a=list(map(float,p))
    H=[list(map(float,row)) for row in G]
    live=[i for i in range(len(p)) if G[i][i]]
    lo,hi=d-1,(d+1)/sqrt(min(a))
    for _ in range(42):
        lam=(lo+hi)/2
        w=[0.]*len(p)
        for _ in range(80):
            change=0.
            for i in live:
                h=H[i][i]
                c=lam*a[i]+sum(H[i][k]*w[k] for k in live if k!=i)
                b=sqrt(c*c+4*h*h/a[i])
                u=2*h/a[i]/(c+b) if c>=0 else (b-c)/(2*h)
                change=max(change,abs(w[i]-u))
                w[i]=u
            if change<1e-12:break
        if dot(a,[u*u for u in w])>1:lo=lam
        else:hi=lam
    for scale in (1,10,1000,10**6,10**10,10**14):
        yield [max(1,round(scale*x)) for x in w]


def step(p,rows,w=None):
    G,d=residual(p,rows)
    require(d>=1)
    if d==1:
        v=next(row for row in G if any(row))
        def length(sign):
            return min(b/(sign*a) for a,b in zip(v,p) if sign*a>0)
        lo,hi=length(1),length(-1)
        return F(1),[(hi/(lo+hi),[b-lo*a for a,b in zip(v,p)]),
                     (lo/(lo+hi),[b+hi*a for a,b in zip(v,p)])]
    if w is not None:
        out=centered(p,G,w)
        require(out is not None and out[0]*d*d<=1)
        return out
    for trial in ([1]*len(p),[G[i][i]/(p[i]*p[i]) for i in range(len(p))]):
        out=centered(p,G,trial)
        if out is not None and out[0]*d*d<=1:return out
    for trial in propose(p,G,d):
        out=centered(p,G,trial)
        if out is not None and out[0]*d*d<=1:return out
    raise ArithmeticError('No certified finite-precision trial; supply a rational w.')


def split(p,rows,k,w=None):
    n=len(p)
    if n<=k:return [(F(1),p)]
    alpha,out=step(p,rows,w)
    complete=[]
    for t,q in out:
        I=[j for j,v in enumerate(q) if v]
        require(len(I)<n and min(q)>=0)
        branches=split([q[i] for i in I],[[a[i] for i in I] for a in rows],k)
        for s,z in branches:
            full=[F(0)]*n
            for i,v in zip(I,z):full[i]=v
            complete.append((t*s,full))
    return complete

def compress(mass,moments,k,w=None):
    n=len(mass)
    require(n>=k>=1 and min(mass)>0)
    p=[F(v)/sum(map(F,mass)) for v in mass]
    rows=[[F(1)]*n]+[list(map(F,a)) for a in moments]
    G,d=residual(p,rows)
    r=n-d
    require(k>=r)
    out=split(p,rows,k,w)
    alpha=F(n-k,d*(k-r+1)) if k<n else F(0)
    require(sum(t for t,q in out)==1)
    require(all(sum(t*q[i] for t,q in out)==p[i] for i in range(n)))
    margin=[[alpha*v for v in row] for row in G]
    for t,q in out:
        require(t>0 and min(q)>=0 and sum(bool(v) for v in q)<=k)
        require(all(dot(a,p)==dot(a,q) for a in rows))
        margin=subtract(margin,[v-u for v,u in zip(q,p)],t)
    positive(margin)
    print('Support',n,'->',k,'rank',r,'leaves',len(out),'bound',alpha,'exact checks passed.')
    return out


if __name__=='__main__':
    mass=[10,1,1,1,1]
    p=[F(u,14) for u in mass]
    w=[1,20,20,19,15]
    alpha,out=step(p,[[F(1)]*5,list(range(5))],w)
    print('First-step bound',alpha,'< .039; first atom of the law:')
    t,q=out[0]
    require(alpha<F(39,1000) and q[0]>0 and not q[4])
    print('Probability',t,'weights',*q)
    compress(mass,[list(range(5))],3,w)
    compress(mass,[list(range(5))],2,w)
    compress([1]*6,[[1,-1,0,0,0,0],[0,0,1,-1,0,0],[0,0,0,0,1,-1]],5)
    compress([1]*9,[],7)
    compress([1]*9,[list(range(9)),[i*i for i in range(9)]],7)
    compress([1,2,3,4,5,6,7,8,9],[list(range(9))],7)
    compress([1,1,2,3,4,3],[[1,0,0,0,0,0],[2,0,0,0,0,0]],4)
