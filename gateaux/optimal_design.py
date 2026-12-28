"""Certified rounding at the two designs and a gap for their second moments."""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from alternating_width import (FULL, PROJ, H, UNIT, S, dot, old, derivatives,
                           certify_root, require)


def fixed(lo, hi, k):
    require(0 <= lo <= hi)
    m = 10**k
    i = (2*m*lo+1)//2
    require(2*i-1 < 2*m*lo <= 2*m*hi < 2*i+1)
    return f"{i//m}.{i%m:0{k}d}"


def verify(X, projected):
    u = certify_root(X, projected)
    G = derivatives(X, projected)[0]
    A, den = old.spline.inverse(G)
    rho = Q(1, 10**48)
    err = Q(2, 10**33)
    total = Q(dot(S,u),H)
    trace_upper = Q()
    print("P0" if projected else "Full", "t (grid), p, signed index from 1")
    for i, (x, v, s) in enumerate(zip(X,u,S)):
        diag = Q(A[i][i]*UNIT,den)
        m = Q(v*s,H)
        require(m > rho and diag > err)
        trace_upper += (diag+err)/(m-rho)
        position = Q(x,H)
        dt = rho if 0<i<8 else Q()
        print(fixed(position-dt, position+dt, 6),
              fixed((m-rho)/(total+9*rho), (m+rho)/(total-9*rho), 8), s*(i+1))
    require(trace_upper < Q("1.594") < Q(8,5))
    print("Normalized inverse trace ceil x1e9:", -(-trace_upper*10**9//1))
    bound = Q(".606594") if projected else Q(".60666")
    require((total-9*rho)*bound**2 > 10**6)
    print("Tail square upper (x1e6):", bound**2)


if __name__ == "__main__":
    verify(FULL,False)
    verify(PROJ,True)
    require(Q(3,2)*(Q("1.001")**2-1) < Q(".055")**2)
