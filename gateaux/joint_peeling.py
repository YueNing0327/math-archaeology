"""Two trial groups above, one direction against all groups below.
Python >= 3.10. Decimal iterations are only a proposal; certification is rational.
"""
from fractions import Fraction as Q
from itertools import combinations
from decimal import Decimal as D, localcontext
from math import lcm
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_deletion import gram_bounds, sqroot, quad
from verify_groups import adjugate_solve, dot
from verify_correlation import require, show

CASES = [
    ("ten (old integer-grid example)", [1000000,1054687+Q(1,2),1179687+Q(1,2),
      1296875,1421875,1554687+Q(1,2),1695312+Q(1,2),1820312+Q(1,2),1945312+Q(1,2),2000000]),
    ("ten (optimized layout)", [1000000,1056559,1176152,1296093,1425662,1559418,
      1694894,1822963,1944924,2000000]),
    ("nine (old example A)", [1000000,1087500,1235000,1380000,1535000,1692500,
      1847500,1960000,2000000]),
    ("nine (optimized layout)", [1000000,1066703,1195014,1340203,1493638,1651191,
      1804878,1937000,2000000]),
]


def decimal_solve(A):
    n=len(A)
    rows=[row+[D(1)] for row in A]
    for i in range(n):
        row=rows[i]
        row=rows[i]=[z/row[i] for z in row]
        for j in range(n):
            if j==i:
                continue
            a=rows[j][i]
            rows[j]=[x-a*y for x,y in zip(rows[j],row)]
    return [row[-1] for row in rows]


def proposal(matrix):
    # Reweight the three norms; only need some nonnegative integer proposal.
    with localcontext() as ctx:
        ctx.prec=52
        H=[[D(x.numerator)/D(x.denominator) for x in row] for row in matrix]
        n=len(H)
        ids=list(range(7))+list(range(n-7,n))
        a,b,c=[D(1)]*3
        for _ in range(450):
            W=[[H[i][j]*(1/a+(1/b if k<7 and l<7 else 1/c if k>=7 and l>=7 else 0))
                for l,j in enumerate(ids)] for k,i in enumerate(ids)]
            z=decimal_solve(W)
            z=[x/sum(z) for x in z]
            left=z[:7]+[D(0)]*(n-7)
            right=[D(0)]*(n-7)+z[7:]
            total=[x+y for x,y in zip(left,right)]
            p,q,r=[quad(H,z).sqrt() for z in (total,left,right)]
            if max(abs(a-p),abs(b-q),abs(c-r))<D('1e-30'):
                break
            a,b,c=p,q,r
        return [[int(x*10**33) for x in row] for row in (left,right)]


def certify(name,xs):
    n=len(xs)
    require(n in (9,10) and xs==sorted(set(xs)) and min(xs)>=10**6 and max(xs)<=2*10**6)
    low,eta=gram_bounds(xs)
    require(eta<Q(1,10**48))
    H=[[(-1)**(i+j)*x for j,x in enumerate(row)] for i,row in enumerate(low)]
    a,b=proposal(H)
    require(min(a+b)>=0 and sum(x>0 for x in a)==sum(x>0 for x in b)==7)
    total=[x+y for x,y in zip(a,b)]
    mass=sum(total)
    def norm_up(z):
        return sqroot(quad(H,z)+eta*sum(z)**2,True)
    den=norm_up(total)
    t=(den+norm_up(a)+norm_up(b))/mass
    target=Q(int(t*10**22)-1,10**22)
    # f=U total/den has norm <=1, beta bounds target*1 - U^* f from above.
    beta=[target-(dot(row,total)-eta*mass)/den for row in H]
    K=[[x - (7*eta if i==j else 0) - beta[i]*beta[j] for j,x in enumerate(row)]
       for i,row in enumerate(H)]
    scale=lcm(*(x.denominator for row in K for x in row))
    M=[[int(x*scale) for x in row] for row in K]
    tested=0
    for J in combinations(range(n),7):
        # Positive principal pivots prove M_J > 0 for every seven-element set.
        adjugate_solve([[M[i][j] for j in J] for i in J],[[1] for _ in J])
        tested+=1
    require(0<target<t and (t<Q(1,1000) if n==10 else target>Q(1,1000)))
    print(name, "nodes x 2,000,000:",[int(2*x) for x in xs])
    print("  L:",*a)
    print("  R:",*b)
    print("  all seven-subset PSD checks:",tested)
    show("  optimal joint cost",target,t,20)


if __name__=="__main__":
    for name,xs in CASES:
        certify(name,xs)
