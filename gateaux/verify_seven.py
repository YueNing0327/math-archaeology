"""Integer/interval verification of the seven-point bound on [1,2].

Only the standard library and the previous round's arithmetic helpers are used.
The JSON data propose rational scalar multipliers and positive regression
weights. They need not have been obtained by an optimal or reproducible fit.
"""
import json
from pathlib import Path
from math import comb, lcm
from fractions import Fraction as Q
import sys

HOME = Path(__file__).resolve().parent
sys.path.insert(0,str(HOME))
from verify_sample_count import gram, upper, T, ERR, M, decimal, root
from verify_correlation import positive_inverse, require

ANCHORS = (0,18,40,64,88,112,126)
D = 10**38    # Gram grid scale
U = 10**11    # scale of Y
L = 10**13    # operator scale
EPS = Q(1,10**12)   # conservative bound on squared-norm rounding errors
require(M == 128 and D*ERR < T)
GRID = [[gram(i,j)*D//T for j in range(M+1)] for i in range(M+1)]
require(all(0<=g<3*D-2 for row in GRID for g in row))
# Worst coefficient sum for c-combinations <=2 and e-combinations <=4.
require(Q(2, D)*(27*4*10**22+6*24*10**11+20)<EPS)
GA = [[GRID[i][j] for j in ANCHORS] for i in ANCHORS]


def dot(x,y):
    require(len(x)==len(y))
    return sum(u*v for u,v in zip(x,y))


def multiply(rows,cols):
    # Return rows times the transpose of cols.
    return [[dot(x,y) for y in cols] for x in rows]


def maps(GArows,Y,weights):
    """Make trial maps A, B via exact rational weighted least squares."""
    require(min(weights)>0 and len(Y)==len(weights)==len(GArows))
    H = list(zip(*GArows))
    HS = [[w*v for w,v in zip(weights,row)] for row in H]
    mat = multiply(HS,H)
    inv = positive_inverse([[Q(x) for x in row] for row in mat])
    denominator = lcm(*(v.denominator for row in inv for v in row))
    coeff = [[int(v*denominator) for v in row] for row in inv]
    c = multiply(list(zip(*HS)),coeff)
    # A and B are represented by 7 rows; denominator L. The map associated
    # to row matrix C sends v(x) to sum_{ij} C_ij G(anchor_i,x) v_j.
    A = [[(L*D*v)//denominator for v in row] for row in zip(*c)]
    B = [[(L*D*v*y)//(denominator*U) for v,y in zip(row,Y)] for row in zip(*c)]
    require(sum(sum(map(abs,row)) for row in A+B) <= (10**11)*L)
    return A,B


def products(G,GArows,coeff):
    # C/L/D stores <v_i,L_j> where L_j is the j-th synthesis vector.
    # (Qmat/L^2/D)_ij=<L_i,L_j>. Its matrix product with the anchor Gram
    # gives the squared Hilbert-Schmidt norm after taking the trace.
    C = multiply(G,coeff)
    Qmat = multiply(coeff,list(zip(*C)))
    hs2 = Q(sum(dot(a,b) for a,b in zip(Qmat,GA)),(L*D)**2)
    return C,multiply(GArows,Qmat),root(hs2+EPS)


# On each cell, use four consecutive nodes, with the active cell in
# position 0, 1 or 2. These are the middle cubic Bernstein control rows
# multiplied by 18 (endpoint controls are 18 times the node vectors).
MID=(((7,18,-9,2),(2,21,-6,1)),
     ((-2,15,6,-1),(-1,6,15,-2)),
     ((1,-6,21,2),(2,-9,18,7)))


def controls(cell):
    r1,r2=MID[cell]
    return [[18*int(j==cell) for j in range(4)], r1, r2,
            [18*int(j==cell+1) for j in range(4)]]


def product_controls(rows,Yc,k):
    # Degree-six coefficient of (v~(x), Y(x) v~(x)).
    left, right = [0]*4,[0]*4
    for i in range(max(0,k-3),min(3,k)+1):
        j=k-i
        factor=comb(3,i)*comb(3,j)
        for h,value in enumerate(rows[i]):
            left[h]+=factor*value*18*U
            right[h]+=factor*value*Yc[j]
    den=comb(6,k)*18*18*U
    require(sum(map(abs,left))<=2*den and sum(map(abs,right))<=4*den)
    return left,right,den


def certify(data):
    left,right,Y,weights=data
    n=right-left+1
    require(type(left)==type(right)==int and n>=4 and len(Y)==n and 0<=left<right<=M)
    require(all(type(v)==int for v in Y+weights))
    G=[row[left:right+1] for row in GRID[left:right+1]]
    R=[[row[k] for k in ANCHORS] for row in GRID[left:right+1]]
    a,b=maps(R,Y,weights)
    ca,aa,ha=products(G,R,a)
    cb,bb,hb=products(G,R,b)

    # Entries for ||(I-A)x||^2 + ||y-Bx||^2, where x and y are
    # combinations of four adjacent grid vectors. Scale L^2 D^3.
    H=L*D
    S=H*H*D
    xx, yx = {},{}
    for i in range(n):
        for j in range(max(0,i-3),min(n,i+4)):
            xx[i,j]=G[i][j]*H**2 - H*(dot(ca[i],R[j])+dot(ca[j],R[i])) \
                   +dot(aa[i],R[j])+dot(bb[i],R[j])
            yx[i,j]=H*dot(cb[i],R[j])
    ranges=[]
    bound=Q(0)
    for cell in range(n-1):
        start=max(0,min(n-4,cell-1))
        rows=controls(cell-start)
        Yc=[dot(row,Y[start:start+4]) for row in rows]
        require(max(map(abs,Yc))<=2*18*U)
        ranges.append((min(Yc),max(Yc)))
        for k in range(7):
            cx,cy,den=product_controls(rows,Yc,k)
            value=0
            for i in range(4):
                a0=start+i
                for j in range(4):
                    b0=start+j
                    value+=cx[i]*xx[a0,b0]*cx[j]-2*cy[i]*yx[a0,b0]*cx[j] \
                           +cy[i]*(H*H)*G[a0][b0]*cy[j]
            bound=max(bound,Q(value,den*den*S))
    # For every cell, v minus its cubic interpolation has norm <= rest.
    # The triangle inequality bounds the induced change in the lifted norm.
    rest=Q(540*3,2*24*M**4)
    lifted=root(bound+EPS)+rest*(3+ha+hb)
    return left,right,lifted,ranges


def covered(certificate,target):
    left,right,bound,intervals=certificate
    if bound>=target:return set()
    low=min(a for a,b in intervals)
    high=max(b for a,b in intervals)
    # Normalize Y on the finite support of a ray. Its minimum and maximum
    # lie in [low,L0] and [R0,high], not necessarily at the extreme x's.
    # Bound the norm of [1 0; -bias/width 2/width] via a PSD test.
    A,B=(target/bound).as_integer_ratio()
    A2,B2=A*A,B*B
    good=set()
    for i,(L1,L0) in enumerate(intervals):
        for j in range(i+44,len(intervals)):
            R0=intervals[j][0]
            width=R0-L0
            if width<=0:continue
            bias=max(abs(low+R0),abs(L0+high))
            if (A2-B2)*(A2*width**2-B2*(36*U)**2)>=A2*B2*bias**2:
                good.add((left+i,left+j))
    return good


def short_support(w7):
    # Chebyshev interpolation on an interval of length <= 44/128.
    # e < 2.72; B_6 = 203.
    eta=2*203*Q(272,100)*Q(44,4*M)**6 * root(Q(comb(12,6),4**6))
    return root(w7**2+eta**2)


def main():
    w7=upper(ANCHORS)
    print("Seven-anchor projection bound:",decimal(w7,True))
    small=short_support(w7)
    print("Small diameter bound:",decimal(small,True))
    goal=Q(1970,10**6)
    require(small<goal)
    data=json.loads((HOME/'seven_windows.json').read_text(encoding='utf8'))
    required={(i,j) for i in range(M) for j in range(i+44,M)}
    print("Endpoint-cell pairs:",len(required))
    sets={}
    for row in data:
        cert=certify(row)
        key=tuple(row[:2])
        sets[key]=covered(cert,goal)
        print(key,decimal(cert[2],True),len(sets[key]),flush=True)
    while required:
        key=max(sets,key=lambda k:len(sets[k]&required))
        new=sets[key]&required
        if not new:break
        required-=new
        print("selected",key,len(new),len(required))
    if required:
        print("Uncovered:",len(required),sorted(required)[:40])
    require(not required)
    print("Certified: Delta_7 <= 0.001970.")


if __name__=='__main__':
    main()
