"""Rational bounds for witness size, d=R=1, I=[1,2]. Python 3.10+.
The proposed anchor indices are fixed integers. No floating point.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, isqrt, lcm
from pathlib import Path
import sys

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_correlation import require,positive_inverse

M=128
N=34
U=10**47
F=factorial(N)
W=[F//factorial(i) for i in range(1,N+1)]
T=F*F*U
ERR=4*F*F+(4*T*(N+2)+(N+1)*factorial(N+1)-1)//((N+1)*factorial(N+1))
A=4*M*M
S=[A*U//(A+i*i) for i in range(2*M*N+1)]
PRODUCTS=[[x*y for y in W] for x in W]


@lru_cache(None)
def entry(i,j):
    """G(1+i/M,1+j/M) times T, rounded down termwise."""
    require(0<=i<=j<=M)
    total=0
    offsets=[k*(M+j) for k in range(1,N+1)]
    for n,row in enumerate(PRODUCTS,1):
        x=n*(M+i)
        total+=sum(c*S[abs(x-y)] for c,y in zip(row,offsets))
    return total


def gram(i,j):
    return entry(min(i,j),max(i,j))


def table(indices):
    k=len(indices)
    require(len(set(indices))==k)
    g=[[gram(i,j) for j in indices] for i in indices]
    # Smaller SPD matrix: its inverse bounds the true inverse from above.
    inv=positive_inverse([[Q(v-(k*ERR if i==j else 0),T)
                           for j,v in enumerate(row)] for i,row in enumerate(g)])
    return g,inv


def form(g,c):
    return sum(x*sum(u*v for u,v in zip(row,c)) for x,row in zip(c,g))


def root(x):
    require(x>=0)
    p=10**36
    return Q(isqrt(x.numerator*p**2//x.denominator)+1,p)


def lower(indices):
    g,inv=table(indices)
    ideal=[sum((-1)**j*x for j,x in enumerate(row)) for row in inv]
    peak=max(map(abs,ideal))
    c=[round(10**24*x/peak) for x in ideal]
    require(all(c))
    mass=sum(map(abs,c))
    center=form(g,c)
    lo,hi=Q(center-ERR*mass**2,T),Q(center+ERR*mass**2,T)
    saved=min(Q(x*x)/inv[i][i] for i,x in enumerate(c))
    require(0<hi-saved<lo)
    return (lo/root(hi-saved)-root(hi))/mass


def upper(indices):
    """Rank k uniform space bound, checked on a grid and then on gaps."""
    g,inv=table(indices)
    common=lcm(*(a.denominator for row in inv for a in row))
    inverse=[[int(x*common) for x in row] for row in inv]
    unit=10**32
    worst=0
    for r in range(M+1):
        if r in indices:
            continue
        v=[gram(i,r) for i in indices]
        a=[sum(x*y for x,y in zip(row,v))*unit//(T*common)
           for row in inverse]
        value=unit**2*gram(r,r)-2*unit*sum(x*y for x,y in zip(a,v))+form(g,a)
        worst=max(worst,value+ERR*(unit+sum(map(abs,a)))**2)
    sampled=root(Q(worst,unit**2*T))
    # ||v''|| < 7. Four nodes: ||v^(4)|| < 540, Lebesgue constant <= 7/4.
    return min(sampled+Q(7,8*M**2),Q(7,4)*sampled+Q(540*3,2*24*M**4))


# The lists are proposals, not assumptions of optimality. Each is checked.
PROPOSALS = {
    3: ([0,32,96,128], [19,109]),
    4: ([3,26,64,102,125], [9,64,119]),
    5: ([0,12,44,95,117,128], [5,40,88,123]),
    6: ([0,9,43,63,96,119,128], [3,26,64,102,125]),
    7: ([0,7,24,56,78,103,122,128], [4,27,50,78,105,125]),
    8: ([1,9,23,42,64,86,105,119,127], [3,19,41,64,88,110,126]),
    9: ([0,4,15,32,53,76,96,113,122,128], [2,15,34,53,73,94,113,126]),
    10: ([0,3,12,26,43,64,84,102,116,125,128], [2,11,28,45,64,82,99,116,127]),
    12: ([0,4,11,22,34,49,64,79,94,106,117,124,128],
         [1,12,27,35,45,66,81,100,112,122,123]),
    15: ([0,1,5,12,21,32,44,57,71,84,96,107,116,123,127,128],
         [0,4,10,19,30,43,57,71,85,98,109,118,124,128]),
    18: ([0,2,5,10,17,25,34,43,53,64,75,85,94,103,111,118,123,126,128],
         [0,2,7,13,21,30,41,52,64,76,87,98,107,115,121,126,128])
}


def decimal(value,up=False):
    scale=10**12
    v=-((-value*scale)//1) if up else value*scale//1
    left,right=divmod(v,scale)
    return f"{left}.{right:012d}"


def main():
    print("Hilbert norm R=1, d=1, I=[1,2]. Delta_m=sup_h (D(h)-D_m(h)).")
    print("All anchors are 1+i/128. Lower endpoints round down, upper endpoints up.")
    print("m   lower           upper           lower witness indices / upper anchor indices")
    for m,(li,ui) in PROPOSALS.items():
        require(len(li)==m+1 and len(ui)==m-1)
        low,high=lower(li),upper(ui)
        require(0<low<=high)
        if m==6:
            require(low>Q(11,10000))
        if m==9:
            require(high<Q(83,100000))
        print(f"{m:2d}  {decimal(low)}  {decimal(high,True)}  {li} / {ui}")


if __name__=='__main__':
    main()
