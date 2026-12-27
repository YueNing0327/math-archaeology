"""Rational verification of an entire triangle of deformed 17-node grids."""
from math import comb, factorial, lcm
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_correlation import require

P, N, L = 9, 23, 17
R, S = 200, 10**35
DEN = lcm(*(comb(P,k) for k in range(P+1)))
FAC = [factorial(i) for i in range(N+2)]
PAIRS = [(i,k-i) for k in range(P+1) for i in range(k+1)]
WEIGHTS = [[(a,comb(r,i)*comb(s,j)*(DEN//comb(P,i+j))) for a,(i,j)
            in enumerate(PAIRS) if i<=r and j<=s] for r,s in PAIRS]
ERROR = Q(1,10**18)


def check_remainder():
    omitted = 4*Q(N+2,(N+1)*FAC[N+1])
    tail = sum(Q((n+m)**(P+1),(2*R)**(P+1)*FAC[n]*FAC[m])
               for n in range(1,N+1) for m in range(1,N+1))
    rounding = Q(N*N*len(PAIRS),S)
    require(omitted+tail+rounding<ERROR)


def controls(i,j):
    """Control values for G(x_i(u,v), x_j(u,v)), times S*DEN."""
    poly=[0]*len(PAIRS)
    for n in range(1,N+1):
        for m in range(1,N+1):
            a=(16+i)*n-(16+j)*m
            b=(16-i)*n-(16-j)*m
            c=j*m-i*n
            den=1024+a*a
            divisor=den*FAC[n]*FAC[m]
            re,im=S*1024,S*32*a
            bp=[1]
            cp=[1]
            for k in range(P+1):
                idx=k*(k+1)//2
                for h in range(k+1):
                    poly[idx+h]+=re*bp[h]*cp[k-h]//divisor
                re,im=-a*re-32*im,32*re-a*im
                divisor*=R*den
                bp.append(bp[-1]*b)
                cp.append(cp[-1]*c)
    return [sum(poly[pos]*weight for pos,weight in row) for row in WEIGHTS]


def positive(matrix):
    """Fraction-free leading minors of a symmetric integer matrix."""
    prev=1
    for k in range(L):
        pivot=matrix[k][k]
        require(pivot>0)
        for i in range(k+1,L):
            for j in range(i,L):
                value=pivot*matrix[i][j]-matrix[k][i]*matrix[k][j]
                matrix[i][j],res=divmod(value,prev)
                require(res==0)
        prev=pivot


def main():
    check_remainder()
    data={(i,j):controls(i,j) for i in range(L) for j in range(i,L)}
    # Use the (0,0) corner as the reference; include its own error.
    for k in range(len(PAIRS)):
        for a,b in [(1000,-905),(-1000,1009)]:
            loss=(abs(a)+abs(b))*L*int(ERROR*S*DEN)
            require(Q(int(ERROR*S*DEN),S*DEN)==ERROR)
            block=[[0]*L for _ in range(L)]
            for (i,j),v in data.items():
                block[i][j]=a*v[k]+b*v[0]-(loss if i==j else 0)
            positive(block)
    print("Degree 9. Gram controls:",len(PAIRS),"; definite matrix tests:",2*len(PAIRS))
    print("Any uniform 17-node grid in [1,2] of span >= 0.995:")
    print("0.905 G0 <= G <= 1.009 G0 (positive-semidefinite order).")
    # Base-grid bound independently proved by verify_seven_grid.py.
    grid=Q(934985607,10**12)
    target=Q(992,10**6)
    require((grid*Q(1009,1000))**2<target**2*Q(905,1000))
    print("With the 0.000934985607 base certificate, the gap is < 0.000992.")


if __name__=="__main__":
    main()
