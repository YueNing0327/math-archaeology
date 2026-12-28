"""Upper bound C_7(p)-||WUp|| on subsets of eight positions.
Fixed adjacent-pair span W from the two-layer projection certificate.
Standard library only. All rounding in the certificate is directed.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, comb
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify_deletion import gram_bounds
from verify_groups import integer_gram, inverse, restrict, Bounds, COST_SCALE
from hidden_cost import CASES
from verify_correlation import require, positive_inverse, dot

E=617*10**9
T=10**30
KNOTS=[0,8,24,43,63,84,103,120,128]


def lower_projected_gram(nodes):
    # H is the Gram matrix of the adjacent-pair sums. The rows of Z
    # are cross Grams. A is only a candidate, not assumed exact.
    n=len(nodes)
    G,eps=gram_bounds(nodes+[10**6+Q(k*10**6,128) for k in KNOTS])
    B=range(8)
    H=[[sum(G[n+i+a][n+j+b] for a in (0,1) for b in (0,1)) for j in B] for i in B]
    Z=[[G[i][n+j]+G[i][n+j+1] for j in B] for i in range(n)]
    hi=positive_inverse(H)
    A=[[Q(round(dot(z,c)*T),T) for c in hi] for z in Z]
    d=max(sum(map(abs,r)) for r in A)
    HA=[[dot(a,h) for h in H] for a in A]
    # Always below the true projected Gram in Loewner order:
    # ||WVa||^2 >= 2 <Va,Ua> - ||Ua||^2.
    safety=n*(1+T*eps*(4*d+4*d*d))
    return [[(T*(dot(Z[i],A[j])+dot(Z[j],A[i])-dot(HA[i],A[j]))
              -(safety if i==j else 0))//1
             for j in range(n)] for i in range(n)]


def check(nodes,limit):
    G=integer_gram(nodes)
    P=lower_projected_gram(nodes)
    best=(0,())
    count=0
    detailed=0
    for J in combinations(range(len(nodes)),8):
        base=Bounds(restrict(G,J)).unit()[0]
        count+=1
        # Skip only if even the trivial surcharge cannot increase max.
        if base+E<=best[0]:
            continue
        det,adj=inverse(restrict(P,J))
        lower=isqrt(COST_SCALE**2*det//(T*sum(sum(map(abs,row)) for row in adj)))
        loss=min(E,isqrt(lower*lower+E*E)+1-lower)
        detailed+=1
        best=max(best,(base+loss,J,base,lower,loss))
    require(count==comb(len(nodes),8) and best[0]<limit*10**9 and COST_SCALE==10**15)
    print("nodes x 10^6:",nodes)
    print("eight-subsets checked:",count,"of which projected Gram used:",detailed)
    print("maximum upper x 10^-15:",best[0],"at zero-based indices",best[1])
    print("deletion upper, projection lower, surcharge upper x 10^-15:",*best[2:])


if __name__=="__main__":
    for sites in CASES:
        check(sites,897)
    check([10**6+j*62500 for j in range(17)],934)
