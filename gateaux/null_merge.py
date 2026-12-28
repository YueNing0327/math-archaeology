"""A genuine ten-site, nine-run P-null probability for the unit Gateaux kernel.
Exact rational certificates; standard Python >=3.10, no external dependencies.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import factorial
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify_correlation import dot, matrix_times, positive_inverse, require, show
from verify_deletion import quad, sqroot

D=10**20
S=10**90
N=64
ETA=Q(1,10**80)
FAC=[factorial(i) for i in range(N+2)]
require(Q(N*N,S)+Q(4*(N+2),(N+1)*FAC[N+1])<ETA)
X=[D+i*(D//100) for i in range(6)]+[2*D-i*(D//500) for i in range(3,-1,-1)]
A=[D+i*(D//128) for i in (0,8,24,43,63,84,103,120,128)]
SIG=[-1,1,-1,1,-1,1,1,-1,1,-1]


@lru_cache(None)
def kernel(x,y):
    width=4*D**2
    return Q(sum(width*S//((width+(n*x-m*y)**2)*FAC[n]*FAC[m])
                 for n in range(1,N+1) for m in range(1,N+1)),S)


def gram(nodes,sig):
    require(len(nodes)==len(sig) and list(nodes)==sorted(set(nodes))
            and D<=nodes[0]<nodes[-1]<=2*D)
    return [[a*b*kernel(x,y) for x,a in zip(nodes,sig)]
            for y,b in zip(nodes,sig)]


def sub(H,J):
    return [[H[i][j] for j in J] for i in J]


def inverse(M):
    n=len(M)
    rows=[row+[Q(int(i==j)) for j in range(n)] for i,row in enumerate(M)]
    for i in range(n):
        k=next(j for j in range(i,n) if rows[j][i])
        rows[i],rows[k]=rows[k],rows[i]
        rows[i]=[x/rows[i][i] for x in rows[i]]
        for j in range(n):
            if j!=i:
                rows[j]=[x-rows[j][i]*y for x,y in zip(rows[j],rows[i])]
    return [row[n:] for row in rows]


def null_probability():
    matrix=[[s*kernel(x,a) for x,s in zip(X,SIG)] for a in A]+[[Q(1)]*10]
    inv=inverse(matrix)
    r=max(sum(map(abs,row)) for row in inv)
    e=10*ETA*r
    require(e<1)
    p=[row[-1] for row in inv]
    require(sum(p)==1 and min(p)>Q(1,100))
    # True masses differ from p componentwise by at most eps.
    eps=e/(1-e)
    require(eps<Q(1,10**60))
    require(matrix_times(matrix,p)==[0]*9+[1])
    print("null system: inverse infinity norm <",1+r//1,"; mass error < 1e-60")
    for i,a in enumerate(p,1):
        show("p"+str(i),a-eps,a+eps,16)
    return p,eps


def before(p,eps):
    H=gram(X,SIG)
    b2=quad(H,p)
    B_lo=sqroot(b2-ETA)-20*eps
    B_hi=sqroot(b2+ETA,True)+20*eps
    beta=matrix_times(H,p)
    caps=[]
    for J in combinations(range(10),7):
        M=sub(H,J)
        for i in range(7):
            M[i][i]-=7*ETA
        caps.append((quad(positive_inverse(M),[beta[i] for i in J]),J))
    cap2,J=max(caps)
    cap=sqroot(cap2,True)
    C_lo=(dot(beta,p)-eps*sum(map(abs,beta)))/cap
    # Actual legal grouping, with two groups of six and four entries.
    C_hi=sum(sqroot(quad(sub(H,J),[p[j] for j in J])+ETA,True)
             for J in (range(6),range(6,10)))+20*eps
    show("before norm",B_lo,B_hi,20)
    print("dual test count",len(caps),"; largest bound on",tuple(j+1 for j in J))
    show("before C7",C_lo,C_hi,20)
    show("before F",C_lo-B_hi,C_hi-B_lo,20)
    require(C_hi<Q(11,10**8))
    return C_lo-B_hi


def after(p,eps):
    mass=p[5]+p[6]
    center=(p[5]*X[5]+p[6]*X[6])//mass
    dx=Q(1,D)+2*eps/(mass-2*eps)
    show("weighted merged location",Q(center,D)-dx,Q(center,D)+dx,18)
    X9=X[:5]+[center]+X[7:]
    p9=p[:5]+[mass]+p[7:]
    H=gram(X9,SIG[:5]+SIG[6:])
    perturb=20*eps+2*dx
    B_lo=sqroot(quad(H,p9)-ETA)-perturb
    B_hi=sqroot(quad(H,p9)+ETA,True)+perturb
    require(B_lo>Q(6,1000))
    show("after norm",B_lo,B_hi,18)
    # The space uses the ROUNDED center, regardless of the true center.
    I=(1,2,4,5,6,7)
    inv=positive_inverse(sub(H,I))
    residual=perturb
    for i,w in enumerate(p9):
        if i in I:
            continue
        b=[H[i][j] for j in I]
        coeff=matrix_times(inv,b)
        d2=H[i][i]-dot(b,coeff)+ETA*(1+sum(map(abs,coeff)))**2
        residual+=w*sqroot(d2,True)
    F_hi=residual**2/(2*B_lo)
    show("after mean distance",0,residual,18)
    show("after F",0,F_hi,20)
    return F_hi


def singular_nine():
    # At a zero of c_6 the remaining eight original sites and x are dependent.
    J=(0,1,2,3,4,5,7,8,9)
    M=[[SIG[i]*kernel(X[i],a) for i in J] for a in A]
    inv=inverse(M)
    r=max(sum(map(abs,row)) for row in inv)
    require(9*r*ETA<1)
    bound=r/(1-9*r*ETA)
    require(bound<124*10**9)
    lo=1527386223897*(D//10**12)
    hi=lo+D//10**12
    require(X[5]<lo<hi<X[6])
    for z in (lo,hi):
        c=matrix_times(inv,[kernel(z,a) for a in A])
        eps=bound*ETA*(1+9*max(map(abs,c)))
        show("coefficient 6 at "+str(z//(D//10**12))+"e-12",c[5]-eps,c[5]+eps,12)
        if z==lo:
            require(c[5]>eps)
            err=eps+4*bound*Q(hi-lo,D)
            require(err<1)
            require(max(c[:5])+err<-179000 and min(c[6:])-err>4700)
        else:
            require(c[5]<-eps)
    print("P-null nine-site sign pattern: -+-+-++-+")


if __name__=="__main__":
    p,eps=null_probability()
    original=before(p,eps)
    merged=after(p,eps)
    require(original>Q(394,10**12) and merged<Q(220,10**12))
    print("strict decrease > 1.74e-10")
    singular_nine()
