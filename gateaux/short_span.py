"""Strong seven-point projection estimate on spans <= 96/128.
Python 3.10+, standard library. See short_span.md.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from verify_secants import D,G,root,decimal,grams,FULL,W,stencil,rest,dot,projection,adjacent,require

require(D==10**38 and FULL==(0,8,24,43,63,84,103,120,128) and W==adjacent(9))
GA,X=grams(FULL,W,0,128)
R=10**16
SLACK=Q(1,10**17)
require(Q(12*(2*10**8)**2,D)<SLACK and Q(4*10**8,D)<SLACK)
EPS=Q(31,10**5)
E=Q(617,10**6)
GOAL=Q(1,1000)
OFFSETS=(0,6,19,35,52,70,86,99,104)
STARTS=(0,8,16,24)


def mat(A,B):
    BT=list(zip(*B))
    return [[dot(r,c) for c in BT] for r in A]


def inv(A):
    # The matrix only proposes an operator. Correctness uses its rounded entries.
    n=len(A)
    B=[list(a)+[Q(int(i==j)) for j in range(n)] for i,a in enumerate(A)]
    for i in range(n):
        require(B[i][i]!=0)
        B[i]=[x/B[i][i] for x in B[i]]
        for j in range(n):
            if i!=j:
                B[j]=[x-y*B[j][i] for x,y in zip(B[j],B[i])]
    return [row[n:] for row in B]


def window(l):
    sites=[l+x for x in OFFSETS]
    M=inv([[Q(a,D) for a in X[v]]+[(-1)**i] for i,v in enumerate(sites)])
    B=[[round(a*R) for a in r] for r in M[:8]]
    require(sum(sum(map(abs,x)) for x in B)<=10**8*R)
    Gsites=[[G[i][j] for i in sites] for j in sites]
    GG=mat(mat(B,Gsites),list(zip(*B)))
    hs=Q(sum(dot(u,v) for u,v in zip(GA,GG)),(D*R)**2)+SLACK
    tr=Q(sum(dot(b,X[i]) for b,i in zip(zip(*B),sites)),D*R)-SLACK
    q=root(hs+8-2*tr)
    peak=Q(0)
    for k in range(l,l+104):
        j,rows=stencil(k,129)
        ids=list(range(j,j+4))+sites
        for row in rows:
            require(sum(map(abs,row))<=36)
            co=mat(mat([row],X[j:j+4]),B)[0]
            c=[u*D*R for u in row]+[-x for x in co]
            total=sum(abs(t) for t in c)
            val=sum(t*u*G[i][j] for i,t in zip(ids,c) for j,u in zip(ids,c))
            peak=max(peak,Q(val+2*total**2,D*(18*D*R)**2))
    eps=root(peak)+Q(16*10**8,D)+rest*(1+root(hs))
    print('Window',l,l+104,'error <=',decimal(eps,True),
          'HS difference <=',decimal(q,True))
    require(eps<=EPS and q<=2)


def main():
    require(projection(FULL,W,0,128)<=E)
    for l in STARTS:
        window(l)
    require(all(any(l<=k and l+104>=min(128,k+1+96) for l in STARTS) for k in range(128)))
    # F7 >= 1054 is checked by verify_sleeves.py. Compare both ends of a convex quadratic.
    a=Q(1,1054**2)
    switch=(a+E**2-GOAL**2)/(2*GOAL)
    require(switch>0 and EPS**2+a<GOAL**2 and EPS+2*switch<E)
    print('Switch value <=',decimal(switch,True))
    print('Eight points, span <= 96/128: C7 - projected norm <= 0.001.')
    global_switch=(Q(1,431**2)+E**2-GOAL**2)/(2*GOAL)
    print('Any eight points: sufficient projected norm >=',decimal(global_switch,True))


if __name__=='__main__':
    main()
