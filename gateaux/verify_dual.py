"""Exact rational upper/lower bounds for the worst single deletion.

Run with Python 3.10+ in this directory. No external packages.
Candidates are just inputs; verification does not assume KKT optimality.
"""
from fractions import Fraction as Q
from importlib import import_module
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify_correlation import dot, matrix_times, positive_inverse, require, show
single=import_module("verify_deletion")
root=single.sqroot
quad=single.quad
ROUND=10**26


def down(y):
    return Q((y*ROUND)//1,ROUND)


def signed(G):
    return [[(-u if (i+j)%2 else u) for j,u in enumerate(row)] for i,row in enumerate(G)]


def candidate(G,Qplus,dlo,dhi,active):
    # Propose a vector on one face. All signs and constraints are checked separately.
    n=len(G)
    block=positive_inverse([[Qplus[i][j] for j in active] for i in active])
    row_sum=list(map(sum,Qplus))
    C=sum(row_sum)
    t=Q(0)
    for _ in range(23):
        mult=matrix_times(block,[dlo[i]+t*row_sum[i] for i in active])
        a=[Q(0)]*n
        for i,m in zip(active,mult):
            a[i]=down(m)
        lam=matrix_times(Qplus,[v-t for v in a])
        lam=[max(dhi[i],down(v)) for i,v in enumerate(lam)]
        t=down((quad(G,lam)-1)/root(sum(lam)**2-C))
    require(min(a)>=0 and max(a)>0)
    require(all(x>=y for x,y in zip(lam,dhi)))
    return a,lam


def alternate_upper(T,Qplus,dlo,a,trial):
    # Work with the larger signed inverse Qplus. Then this one-dimensional
    # envelope is below every true b = lambda^T H lambda - 1.
    C=sum(map(sum,Qplus))
    Lmin=sum(dlo)
    A=dot(a,dlo)
    slope=dot(a,list(map(sum,Qplus)))/C
    rem=quad(Qplus,a)-C*slope**2
    require(0<C<Lmin**2 and rem>0 and slope>0)
    require(Lmin<=trial and slope*trial<A)
    gap0=root(Lmin**2-C)
    # l''(L) lower bound for the difference between our quadratic envelope
    # and the required RHS, up to the cutoff L=A/slope.
    goal0=1/(T*(Lmin+gap0))**2
    mu=2*(1/C+slope**2/rem)-goal0*(4/gap0**2+2*Lmin/gap0**3)
    require(mu>0)
    # At the trial L, enclose both objective and derivative from outside.
    L=trial
    gaplo,gaphi=root(L*L-C),root(L*L-C,True)
    upper=1/(T*(L+gaplo))**2
    lower=1/(T*(L+gaphi))**2
    value=L*L/C-1+(A-slope*L)**2/rem-upper
    grad=2*L/C-2*slope*(A-slope*L)/rem
    gm=max(abs(grad+2*upper/gaplo),abs(grad+2*lower/gaphi))
    return value-gm**2/(2*mu)>0


def check(nodes,active):
    n=len(nodes)
    K,err=single.gram_bounds(nodes)
    lower=single.shift_inverse(K,n*err)
    upper=single.shift_inverse(K,-n*err)
    dlo=[root(lower[i][i]) for i in range(n)]
    dhi=[root(upper[i][i],True) for i in range(n)]
    # An adjacent equal-sign pair rules out all non-alternating maxima.
    error=max(upper[i][i]-lower[i][i] for i in range(n))
    rho=max((lower[i][i+1]+error)/(dhi[i]*dhi[i+1]) for i in range(n-1))
    require(-1<rho<0)
    other=root((1+rho)/(1-rho),True)/sum(dlo)
    # Alternating signs; trial gives a certified lower bound.
    H,qlo,qhi=map(signed,(K,lower,upper))
    a,lam=candidate(H,qhi,dlo,dhi,active)
    L=sum(lam)
    bmax=quad(H,lam)+err*L**2-1
    cmin=sum(map(sum,qlo))
    require(bmax>0 and 0<cmin<L**2)
    witness=1/(root(bmax,True)*(L+root(L**2-cmin,True)))
    require(witness>other)
    print("n =",n,"nodes, denominator 10^6:",nodes)
    print("support of multiplier (one-based):",[i+1 for i in active])
    print("multipliers, denominator 10^26:",[int(m*ROUND) for m in a])
    show("nonalternating upper, outward",other,other,16)
    prec=10**20
    T=Q(1+(witness*prec)//1,prec)
    require(alternate_upper(T,qhi,dlo,a,L))
    show("all-data worst deletion gap",witness,T,20)
    require(T-witness<=Q(1,prec))
    return witness,T


def main():
    print("Unit model. Upper endpoints are for specified configurations ONLY.")
    for (nodes,_),active in zip(single.WITNESSES,[(0,3,7),(0,3,4,8)]):
        check(nodes,active)
    print("The lower endpoints also apply to the continuous worst gaps by the hat extension.")


if __name__=="__main__":
    main()
