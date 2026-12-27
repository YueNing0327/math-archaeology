"""All [1,2] supports with at most one sign reversal: seven-point loss.
Python 3.10+ standard library. Multiplication uses exact integers.
"""
from pathlib import Path
from fractions import Fraction as Q
from importlib import import_module
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
width=import_module("verify_widths")
from verify_correlation import require, positive_inverse, dot
from verify_sample_count import decimal,root

D,K,M,S=width.D,width.K,width.M,width.S
require(M==128 and D==10**38)
sample=width.sample
anchors=[0,14383075,39170337,64853878,91009397,115575622,128000000]
points=range(M+1)
L=Q(7,8*M*M)
TARGET=Q(425,10**6)
SLOPE=Q(53,100)


def separator():
    m=Q(38,10)
    A=[Q(sample(i*K,0),D) for i in points]
    B=[Q(sample(i*K,M*K),D) for i in points]
    F=[a+b for a,b in zip(A,B)]
    e=Q(2,D)
    require(min(F)-Q(344,100)*L>m)
    derivative=Q(3,2)
    require(M*(max(abs(u-v) for u,v in zip(F,F[1:]))+2*e)+Q(344,100)*7/(2*M)<derivative)
    unit=Q(412,1000)
    for r in (Q(43,100),Q(515,1000)):
        norm2=r*r*A[0]-2*r*(1-r)*B[0]+(1-r)**2*B[-1]
        require(norm2+e<unit**2)
        slack=[b-r*f if r<Q(1,2) else r*f-b for b,f in zip(B,F)]
        require(min(slack)>unit*L+e)
    ratio_rate=2*unit/m
    bound=(7*unit+2*derivative*ratio_rate)/m
    secant=M*min(b2/(f2+2*e)-(b+e)/f for b,b2,f,f2 in zip(B,B[1:],F,F[1:]))
    rate=secant-bound/(2*M)
    require(rate*m/unit>SLOPE)
    print("Unit separating function: slope >=",decimal(rate*m/unit))


def tilted_space():
    G=[[sample(i,j) for j in anchors] for i in anchors]
    V=[[G[i][j]+G[i+1][j]+G[i][j+1]+G[i+1][j+1]
        for j in range(6)] for i in range(6)]
    inverse=positive_inverse([[Q(v) for v in row] for row in V])
    # Linear predictor coefficients are rounded once, defining real vectors.
    coeff=[]; gt=[]; sizes=[]; g=[]
    for j in points:
        row=[sample(j*K,a) for a in anchors]
        d=[x+y for x,y in zip(row,row[1:])]
        c=[(S*dot(z,d))//1 for z in inverse]
        coeff.append(c)
        gt.append(d)
        sizes.append(S+2*sum(map(abs,c)))
        g.append(sum(d))
    require(min(g)>23*D)
    # g/D is the actual inner product to within 24/D from below.
    require(all(1000*(max(u,v)+24) <= 1015*min(u,v) for u,v in zip(g,g[1:])))
    vg=[[dot(row,b) for row in V] for b in coeff]
    def inner(i,j):
        return (S*S*sample(i*K,j*K)-S*(dot(coeff[i],gt[j])+dot(coeff[j],gt[i]))
                +dot(coeff[i],vg[j]))
    diag=[inner(i,i) for i in points]
    require(max(Q(x+2*y*y,D*S*S) for x,y in zip(diag,sizes))<Q(3,1000)**2)
    worst=Q(0)
    for i in points:
        for j in range(i):
            val=g[j]**2*diag[i]+g[i]**2*diag[j]-2*g[i]*g[j]*inner(i,j)
            err=2*(g[j]*sizes[i]+g[i]*sizes[j])**2
            # Allow either ordering (either g_i or g_j in denominator).
            val=Q((val+err)*M,D*S*S*min(g[i],g[j])**2*(i-j))
            worst=max(worst,val)
    # To use true g values instead of g/D, the pair's numerator vector
    # changes by <= 48/D * .003, and the true denominator only increases.
    node=Q(430,10**6)
    require((root(worst)+Q(48*12*3,23*D*1000))**2<node)
    print("Squared chord constant at grid vertices <=",decimal(node,True))
    # g_H norm <= 12(e-1) < 21.  Interpolation in x only.
    rem=L*(1+Q(21*3,23*1000))
    k=node*Q(1015,1000)
    budget=(rem/TARGET)**2+k/(2*SLOPE*TARGET)
    require(budget<1)
    print("Continuous interpolation budget fraction <=",decimal(budget,True))


if __name__=="__main__":
    separator()
    tilted_space()
    print("At most one sign reversal: C_7 - B <=",decimal(TARGET,True))
