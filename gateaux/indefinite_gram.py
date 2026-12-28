"""Indefinite Gram majorants for the eight adjacent sums. Pure Python 3.10+."""
import sys, json
from pathlib import Path
from fractions import Fraction as Q
from math import lcm
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify_secants import G,D,FULL,rest,require,positive_inverse,products,stencil,root,dot,decimal

S=10**22
PP=10**6
DEN=PP*S*D**2
J=range(8)
require(D==10**38 and FULL==(0,8,24,43,63,84,103,120,128))
require(rest==Q(540*3,2*24*128**4))
X=[[row[i]+row[j] for i,j in zip(FULL,FULL[1:])] for row in G]
K=[[X[FULL[i]][j]+X[FULL[i+1]][j]+10000*(i==j) for j in J] for i in J]
V=positive_inverse([[Q(n,D) for n in row] for row in K])
U=[[round(S*x)-8*(i==j) for j,x in enumerate(row)] for i,row in enumerate(V)]
F=products(products(X,U),X)



def halves(rows):
    a,b,c,d=rows
    def combine(u):
        return [dot(u,t) for t in zip(a,b,c,d)]
    new=[combine(x) for x in ((8,0,0,0),(4,4,0,0),(2,4,2,0),(1,3,3,1),
                              (0,2,4,2),(0,0,4,4),(0,0,0,8))]
    return new[:4],new[3:]

def refine(rows):
    return [c for h in halves(rows) for q in halves(h) for c in q]

def verify(row):
    l,r,k,axes=row
    n=r+1-l
    require(len(axes)==8 and all(len(a)==n and all(type(x)==int for x in a) for a in axes))
    H=[[(G[i][j]+10000*(i==j))*D*S*PP-(PP+k)*F[i][j]
        for j in range(l,r+1)] for i in range(l,r+1)]
    links=products(H,axes)
    normal=products(axes,list(zip(*links)))
    inverse=positive_inverse([[Q(-v) for v in line] for line in normal])
    den=lcm(*(u.denominator for line in inverse for u in line))
    M=[[int(u*den) for u in line] for line in inverse]
    max_top=0
    for cell in range(n-1):
        start,rows=stencil(cell,n)
        src=range(start,start+4)
        for c in (refine(rows) if k==120 else rows):
            require(sum(c)==(18*64 if k==120 else 18))
            w=[dot(c,a) for a in zip(*links[start:start+4])]
            raw=dot(c,[dot(c,H[i][start:start+4]) for i in src])
            top=den*raw+dot(w,[dot(w,vec) for vec in M])
            require(top>=0)
            max_top=max(max_top,top)

    rho=root(Q(max_top,den*(18*64 if k==120 else 18)**2*DEN))
    # For r<=.002, B<=sqrt(rho^2+(1+eta)(r+rest)^2)+rest.
    eta=Q(k,PP)
    price=root(rho*rho+2*(1+eta)*rest*(Q(4,1000)+rho+2*rest))
    return rho,price


def check():
    data=json.loads(Path(__file__).with_suffix('.json').read_text('ascii'))
    require([a[:3] for a in data]==[[0,128,120]]+
            [[i,i+114,180000] for i in (0,4,8,12,14)])
    for i in range(128):
        require(any(l<=i and min(128,i+111)<=r for l,r,k,_ in data[1:]))
    for row in data:
        l,r,k,_=row
        u,v=verify(row)
        print('Interval',l,r,'penalty x1e6',k,'raw',decimal(u,True),
              'corrected',decimal(v,True),flush=True)
        require(v<=Q(609 if k==120 else 576,10**6))
    print('All six indefinite Gram bounds verified; W length <= .002.')


if __name__=='__main__':
    check()
