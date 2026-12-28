"""Two open bands, seven common middle sites, any finite number of outer sites.
No trial coefficients. Python 3.10+ standard library, rational enclosures.
"""
from fractions import Fraction as F
from math import comb, isqrt
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from overlap import (NINE,K,D,EPS,require,sqroot,positive_inverse,positive_frame,
                        det,basis,dot,mv,reported)
from verify_secants import stencil,rest

CORE=NINE[1:-1]
R=range(7)
SIG=[(-1)**(i+1) for i in R]
GRAM=[[SIG[i]*SIG[j]*K[CORE[i]][CORE[j]] for j in R] for i in R]
FIX=10**13
PAD=F(1,10**10)


def inverse_bounds():
    def inverse(delta):
        return positive_inverse([[F(GRAM[i][j],D)+delta*int(i==j) for j in R] for i in R])
    lo=inverse(7*EPS)
    hi=inverse(-7*EPS)
    err=max(hi[i][i]-lo[i][i] for i in R)
    require(0<=err<F(1,10**20))
    return lo,hi,err


def spline(frame,cell,k):
    v=[basis(k,j) for j in range(8)]
    require(min(v)>=0 and sum(v)==5040)
    return [dot(v,row) for row in zip(*frame[cell:cell+8])]


def ray_coeff(frame,core_rows,determinant,cell,k):
    new=[-s for s in spline(frame,cell,k)]
    a=[F(det(core_rows[:i]+[new]+core_rows[i+1:]),determinant) for i in R]
    require(sum(a)>=0)
    return a


def cubic(cell,k):
    first,rows=stencil(cell,129)
    w=[sum(comb(3,i)*comb(4,k-i)*rows[i][j] for i in range(max(0,k-4),min(k,3)+1))
       for j in range(4)]
    v=[F(x,18*comb(7,k)) for x in w]
    require(sum(v)==1 and sum(map(abs,v))<=2)
    return list(range(first,first+4)),v


def controls(inverses,frame,core_rows,determinant,cell,k):
    lo,hi,err=inverses
    j=6 if cell<8 else 0
    a=ray_coeff(frame,core_rows,determinant,cell,k)
    mass=1+sum(a)
    indices,v=cubic(cell,k)
    h=[SIG[i]*sum(F(K[CORE[i]][l],D)*y for l,y in zip(indices,v)) for i in R]
    b=mv(lo,h)
    norm2=sum(F(K[l][m],D)*x*y for l,x in zip(indices,v) for m,y in zip(indices,v))
    # |h_i-h_i^0| <= 2 EPS; squared norm error <= 4 EPS.
    bh=err*sum(map(abs,h))+2*EPS*max(sum(map(abs,row))+7*err for row in lo)
    proj_err=bh*sum(map(abs,h))+2*EPS*(sum(map(abs,b))+7*bh)
    dl=sqroot(lo[j][j])
    du=sqroot(hi[j][j],True)
    require(0<dl<=du)
    g0=b[j]/dl
    gerr=bh/dl+abs(b[j])*(du-dl)/(dl*du)
    d2=norm2+4*EPS-dot(b,h)+proj_err+(abs(g0)+gerr)**2
    # Upper coefficient multiplying the unit normal e_j, divided by ray mass.
    shift=(sqroot(d2,True)-g0+gerr)/mass
    require(shift>=0)
    p=[round((a[i]+b[i])*FIX/mass) for i in R]
    y=[round(shift*lo[i][j]*FIX/dl) for i in R]
    # Column norm < 2; fixed-point rounding and inverse error together.
    require(2*7*(F(1,FIX)+bh/mass)<PAD)
    normal_err=7*err/dl+sum(abs(lo[i][j]) for i in R)*(du-dl)/(du*dl)
    require(2*(F(7,FIX)+shift*normal_err)<PAD)
    return p,y


def upper_ng(q):
    # Units of 10^-13 for the vector with coefficients q/FIX.
    a=dot(q,mv(GRAM,q))+2*sum(map(abs,q))**2
    return isqrt(a//D)+1


def main():
    print("Coordinates t=128(x-1); middle:",CORE,"exterior [0,8), (120,128].")
    frame=positive_frame()
    middle=[[SIG[i]*z for z in spline(frame,CORE[i],0)] for i in R]
    denominator=det(middle)
    require(denominator!=0)
    inverses=inverse_bounds()
    cells=list(range(8))+list(range(120,128))
    data=[controls(inverses,frame,middle,denominator,k,j) for k in cells for j in range(8)]
    best=0
    total=0
    for i,(p,y) in enumerate(data):
        for q,z in data[:i+1]:
            delta=[a-b for a,b in zip(p,q)]
            c=upper_ng(delta)
            left=upper_ng([a+b for a,b in zip(delta,y)])
            right=upper_ng([b-a for a,b in zip(delta,z)])
            best=max(best,max(c,left)+max(c,right))
            total+=1
    require(total==8256)
    print("ordered controls (including shared boundaries):",len(data),"unordered pairs:",total)
    ratio=F(best,2*FIX)
    bound=ratio+3*PAD+4*rest
    reported("  paired-control upper",ratio)
    reported("  after interpolation and arithmetic margins",bound)
    require(bound<F(1,1000))


if __name__=="__main__":
    main()
