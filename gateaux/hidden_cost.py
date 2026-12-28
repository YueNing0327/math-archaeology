"""An eight-coordinate obstruction on nine sites. Python 3.10+, standard library.

For each table compute:
 - an upper bound on the actual worst loss over all data,
 - the best hidden norm of a rank-eight map,
 - the least possible hidden norm if EVERY hidden direction must be
   chargeable in groups of seven for an absolute cost of at most .001.
Only integer/rational checks certify the bounds. Decimal is a proposal engine.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import combinations, product
from math import lcm
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from joint_peeling import decimal_solve
from verify_deletion import gram_bounds, quad, shift_inverse, sqroot
from verify_groups import integer_gram, deletion_chain, adjugate_solve
from verify_correlation import show, dot, require

CASES=[
    [1000000,1066703,1195014,1340203,1493638,1651191,1804878,1937000,2000000],
    [1000000,1069839,1196486,1340394,1494137,1651920,1804570,1934789,2000000]
]
TARGET=Q(1,1000)
N=9
II=range(N)
SIGN=tuple((-1)**i for i in II)


def propose(H, price):
    # Two normalized groups on sites [0..6] and [2..8]. Solve for their
    # relative quadratic penalties via a two-variable Newton iteration.
    with localcontext() as ctx:
        ctx.prec=62
        G=[[D(v.numerator)/D(v.denominator) for v in row] for row in H]
        sites=[*range(7),*range(2,9)]
        def evaluate(x,y):
            K=[[G[i][j]*(1+(x if a<7 and b<7 else y if a>=7 and b>=7 else 0))
                for b,j in enumerate(sites)] for a,i in enumerate(sites)]
            u=decimal_solve(K)
            v=[k/sum(u) for k in u]
            left=v[:7]+[D(0)]*2
            right=[D(0)]*2+v[7:]
            total=[a+b for a,b in zip(left,right)]
            A,B,F=[quad(G,w).sqrt() for w in (left,right,total)]
            return A+B-D('.001')+D('1e-28'), x*A-y*B, left,right,x*A/F
        x=y=D(price)
        eps=D('1e-26')
        for _ in range(12):
            u,v,*_=evaluate(x,y)
            if max(abs(u),abs(v))<D('1e-46'): break
            a,b,*_=evaluate(x+eps,y)
            c,d,*_=evaluate(x,y+eps)
            a,b,c,d=(a-u)/eps,(b-v)/eps,(c-u)/eps,(d-v)/eps
            den=a*d-b*c
            x,y=x-(d*u-c*v)/den,y-(a*v-b*u)/den
        _,_,a,b,mu=evaluate(x,y)
        return [int(t*10**38) for t in a],[int(t*10**38) for t in b],Q(int(mu*10**32),10**32)


def check(X,x0):
    print("Nine nodes, denominator 10^6:",X)
    actual=deletion_chain(integer_gram(X))
    require(actual<=950*10**9)
    G,err=gram_bounds(X)
    low=shift_inverse(G,N*err)
    high=shift_inverse(G,-N*err)
    # Exact l1-to-Hilbert minimum via the inverse sign cube.
    comps=[(quad(high,(1,)+u),(1,)+u) for u in product((1,-1),repeat=N-1)]
    top,sg=max(comps)
    require(sg==SIGN)
    old_lo=1/sqroot(top,True)
    old_hi=1/sqroot(quad(low,SIGN))
    other=1/sqroot(max(v for v,s in comps if s!=SIGN),True)
    show("Unrestricted minimum norm on l1 sphere",old_lo,old_hi,18)
    show("Non-alternating lower certificate",other,other,15)
    require(old_hi<Q(606,10**6) and other>Q(670,10**6))
    H=[[v*SIGN[i]*SIGN[j] for j,v in enumerate(row)] for i,row in enumerate(G)]
    left,right,mu=propose(H,x0)
    require(mu>0 and min(left+right)>=0 and left[7:]==right[:2]==[0,0])
    u=[x+y for x,y in zip(left,right)]
    require(min(u)>0)
    def upper(z):
        return sqroot(quad(H,z)+err*sum(z)**2,True)
    a,b,f=map(upper,(left,right,u))
    m=sum(u)
    require(a+b<m*TARGET)
    bound=f/m
    # g=Uu/f is in the unit ball. Certify the dual inequality on
    # ALL groups, including those not used by the proposal.
    cut=Q(int(bound*10**22)-1,10**22)
    eta=cut+mu*TARGET
    beta=[(eta-(dot(row,u)-err*m)/f)/mu for row in H]
    K=[[H[i][j]-beta[i]*beta[j]-(7*err if i==j else 0) for j in II] for i in II]
    fac=lcm(*(v.denominator for row in K for v in row))
    Z=[[int(t*fac) for t in row] for row in K]
    checked=0
    for J in combinations(II,7):
        adjugate_solve([[Z[i][j] for j in J] for i in J],[[1] for _ in J])
        checked+=1
    require(checked==36 and bound<other)
    print("positive multiplier:",mu)
    print("left:",left)
    print("right:",right)
    print("seven-site PSD tests:",checked)
    show("Hidden norm at absolute budget .001",cut,bound,20)
    require(cut>Q(630,10**6))
    guaranteed=TARGET+(cut-Q(617,10**6))/mu
    show("If hidden norm <= .000617, absolute cost >=",guaranteed,guaranteed,14)


if __name__=="__main__":
    for X,x0 in zip(CASES,["4","5"]):
        check(X,x0)
