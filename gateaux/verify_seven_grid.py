"""A certificate for *all* data on the grid 1+j/16, j=0,...,16.

Python 3.10+, standard library. No floating point. The .md proof gives
the shifted-face test, the two sign states and the rounding conventions.
"""
from importlib import import_module
from math import comb, isqrt
from pathlib import Path
from fractions import Fraction
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_correlation import require, positive_inverse
deletion = import_module("verify_deletion")

N, M = 17, 7
P = 10**12
U = P*P
E = U//10**8
ALL = (1 << N)-1
ALTERNATING = [0]*(ALL+1)
OTHER = [0]*(ALL+1)
SEEN = bytearray(ALL+1)
COUNT = [0]*(N+1)
MAXIMUM = [[0,0] for _ in range(N+1)]


def grid_inverse():
    g, eta = deletion.gram_bounds([10**6+62500*j for j in range(N)])
    q = positive_inverse(g)
    require(max(q[i][i] for i in range(N)) < 10**10)
    require(N*N*10**10*eta < Fraction(1,U))
    # Relative order errors for computing the inverse, rounding it,
    # and rounding each subsequent Schur complement. See proof.
    loss = 1+3*N*N*(N-M)
    require(loss*2*10**10 < E and 2*loss<U)
    return [[int(x*U) for x in row] for row in q]


def omit(q, i):
    keep = [j for j in range(len(q)) if j!=i]
    d = q[i][i]
    require(d>0)
    col = [q[i][j] for j in keep]
    return [[q[k][j]-q[k][i]*v//d for j,v in zip(keep,col)] for k in keep]


def root_ratio(r):
    require(-P<r<P)
    return isqrt(U*(P-r)//(P+r))


def payment(b, length, square):
    require(length*length>square and b>0)
    divisor=b*(length+isqrt(length*length-square))
    return (P*U+divisor-1)//divisor


def correlations(i,j,qhi,dlo,dhi):
    den=dlo[i]*dlo[j] if qhi>=0 else dhi[i]*dhi[j]
    return -((-qhi*P)//den)


def shifted_bound(q, dlo, dhi, length, fees):
    """Alternating signs only. q is already conjugated by the signs."""
    n=len(dlo)
    index=range(n)
    total=sum(map(sum,q))
    lo,hi=total-E*n*n,total+E*n*n
    require(0<lo<=hi)
    r=[[P if i==j else correlations(i,j,q[i][j]+E,dlo,dhi)
        for j in index] for i in index]
    paid=max(fees)
    b=root_ratio(min(map(min,r)))
    if min(fees)==paid:
        return paid+payment(b,length,hi)
    rows=[sum(row) for row in q]
    require(min(rows)>E*n)
    lower=[(x-E*n)//d for x,d in zip(rows,dhi)]
    upper=[(x+E*n+d-1)//d for x,d in zip(rows,dlo)]
    levels=[(t,[j for j in index if fees[j]>t]) for t in sorted(set(fees)) if t<paid]
    h=[P]*n
    pairs=[(i,j,2*(P+r[i][j])) for i in index for j in range(i)]
    require(min(a for i,j,a in pairs)>0)
    # Every update preserves the lower-bound invariant. The number
    # of passes affects tightness only, and is not a convergence claim.
    for _ in range(3):
        for t, blocked in levels:
            z=b*(paid-t)//P
            target=isqrt(U+2*z*length+z*z*lo//U)
            base=[(j,(h[j]+z*lower[j]//P)*P) for j in blocked]
            for i in index:
                cap=target
                for j,num in base:
                    ratio=r[i][j]
                    if ratio>0 and num<cap*ratio:
                        cap=num//ratio
                new=cap-(z*upper[i]+P-1)//P
                if new>h[i]:
                    h[i]=new
        length=sum(u*v for u,v in zip(h,dlo))//P
        norm=max((h[i]+h[j])**2*P//a for i,j,a in pairs)
        b=max(b,isqrt(max(0,norm-U)))
    return paid+payment(b,length,hi)


def visit(mask, bits, start, q):
    n=len(bits)
    # All deletions preceding start have been visited in previous subtrees.
    if n>M+1:
        for j in range(start,n):
            visit(mask^bits[j], bits[:j]+bits[j+1:], j, omit(q,j))
    children=[mask^bit for bit in bits]
    require(not SEEN[mask] and (n==M+1 or all(SEEN[u] for u in children)))
    a=[ALTERNATING[u] for u in children]
    o=[OTHER[u] for u in children]
    dlo=[isqrt(q[i][i]-E) for i in range(n)]
    dhi=[isqrt(q[i][i]+E)+1 for i in range(n)]
    require(min(dlo)>0)
    length=sum(dlo)
    absolute=sum(sum(map(abs,row)) for row in q)+E*n*n
    # A non-alternating sign string has a same-sign adjacent pair.
    # Unless one of those two sites is removed this pair survives.
    largest=max(o)
    second=0
    for j in range(n-1):
        upper=correlations(j,j+1,q[j][j+1]+E,dlo,dhi)
        charge=payment(root_ratio(upper),length,absolute)
        second=max(second,charge+max(largest,a[j],a[j+1]))
    signed=[[(-x if (i+j)%2 else x) for j,x in enumerate(row)] for i,row in enumerate(q)]
    # Alternation survives endpoint removal; interior removal creates a defect.
    first=shifted_bound(signed,dlo,dhi,length,[a[0],*o[1:-1],a[-1]])
    ALTERNATING[mask],OTHER[mask]=first,second
    SEEN[mask]=1
    COUNT[n]+=1
    MAXIMUM[n][0]=max(MAXIMUM[n][0],first)
    MAXIMUM[n][1]=max(MAXIMUM[n][1],second)


def show(x):
    return f"{x//P}.{x%P:012d}"


def main():
    print("Seven-point certificate on x=1+i/16 for 0<=i<=16; R=d=1.",flush=True)
    visit(ALL,[1<<i for i in range(N)],0,grid_inverse())
    print("support, subsets, alternating upper, other upper")
    for n in range(M+1,N+1):
        require(COUNT[n]==comb(N,n))
        print(n,COUNT[n],*(show(x) for x in MAXIMUM[n]))
    worst=max(ALTERNATING[ALL],OTHER[ALL])
    require(worst+4*15*10**6<P//1000)
    print("Subsets checked:",sum(COUNT))
    print("All grid data and signs: gap <=",show(worst))
    print("All sites within 0.000015 of the grid: gap <=",show(worst+4*15*10**6))
    print("The intervening parts of [1,2] are NOT certified by this calculation.")


if __name__=="__main__":
    main()
