"""Five changes near an arithmetic progression, arbitrary numbers of sites.
Exact validation of all proposed polynomials. No float or NumPy required.
"""
import json
from pathlib import Path
from itertools import product, combinations
from functools import lru_cache
from math import factorial, comb, isqrt, prod
from fractions import Fraction as Q
from collections import Counter
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from verify_groups import adjugate_solve
from verify_correlation import require, dot

M=256
L=10**12
D=10**39
A=(2*1280**2)**3
R=10**14
T=903*R//10**6
SITES=[round(Q(M*i,20)) for i in range(21)]
F=factorial(36)
COEFF=[F//factorial(i) for i in range(1,37)]
B=4*M*M
K=[B*D*10**6//(B+i*i) for i in range(2*M*36+1)]
require(Q(4,D*10**6)+4*Q(38,37*factorial(37))<Q(1,D))
IDS=range(7)
UNIT=[[int(i==j) for j in IDS] for i in IDS]
Z=[[A*(x-128)**i//128**i for i in IDS] for x in range(M+1)]


def ceildiv(n,d):
    return -(-n//d)


def root(n,d):
    require(n>=0 and d>0)
    return isqrt((n*R*R)//d)+1


@lru_cache(None)
def gram(i,j):
    if i>j:return gram(j,i)
    ofs=[(M+j)*h for h in range(1,37)]
    val=0
    for k,w in enumerate(COEFF,1):
        x=k*(M+i)
        val+=w*sum(c*K[abs(x-y)] for c,y in zip(COEFF,ofs))
    return val//(10**6*F**2)


G=[[gram(i,j) for j in SITES] for i in range(M+1)]
H=[G[j] for j in SITES]
for i in range(M+1):
    for j in range(max(0,i-2),i+1):gram(i,j)


def polynomial(corner):
    p=[1]
    for j in corner:
        p=[(128-j)*l+128*r for l,r in zip(p+[0],[0]+p)]
    return p+[0]


def separator_norm(Qmat,mass,knots):
    # Qmat is the approximate Gram of the seven numerator vectors times D*L^2.
    pad=14*max(mass)**2
    low=[[x-(pad if i==j else 0) for j,x in enumerate(row)] for i,row in enumerate(Qmat)]
    det,adj=adjugate_solve(low,UNIT)
    high=0
    for c in product(*knots):
        v=polynomial(c)
        high=max(high,sum(x*dot(row,v) for x,row in zip(v,adj)))
    require(high>0)
    return root(high*D*L*L,det*128**10)


@lru_cache(None)
def denominator(q,k,h):
    # (1 + q/2 * (x - 3/2 - h/20)^2)^k, scaled by A
    ds=[(2*1280**2+q*((i-128)*5-64*h)**2)**k*(2*1280**2)**(3-k) for i in range(M+1)]
    radius=Q(10+abs(h),20)
    md=[sum(comb(k,j)*Q(q,2)**j*prod(range(2*j-r+1,2*j+1))*radius**(2*j-r)
            for j in range(k+1) if 2*j>=r) for r in range(5)]
    fourth=sum(comb(4,j)*a*b for j,(a,b) in enumerate(zip(md,[540,46,7,2,2])))
    return ds,ceildiv(fourth.numerator,fourth.denominator),ceildiv(md[2].numerator,md[2].denominator)


def residuals(coeff,q,k,h):
    ds,md4,md2=denominator(q,k,h)
    mass=[sum(map(abs,row)) for row in coeff]
    inner=[[dot(row,vec) for vec in coeff] for row in G]
    matrix=[[dot(row,c) for c in coeff] for row in zip(*(inner[j] for j in SITES))]
    md4R=R*md4+sum(16*factorial(j)//factorial(j-4)*root(matrix[j][j]+2*mass[j]**2,D*L*L)
                   for j in (4,5,6))
    sizes=[L*d+dot(list(map(abs,z)),mass) for d,z in zip(ds,Z)]
    mp=[[dot(z,row) for row in matrix] for z in Z]
    def value(i,j):
        vi=ds[i]*L
        vj=ds[j]*L
        return vi*vj*gram(i,j)-vi*dot(inner[i],Z[j])-vj*dot(inner[j],Z[i])+dot(mp[i],Z[j])
    diag=[value(i,i) for i in range(M+1)]
    one=[value(i,i+1) for i in range(M)]
    den=A*A*L*L*D
    node=[root(v+2*b*b,den) for v,b in zip(diag,sizes)]
    differences=[0]*(M+1)
    for i in range(1,M):
        s=sizes[i-1]+2*sizes[i]+sizes[i+1]
        v=diag[i-1]+4*diag[i]+diag[i+1]-4*(one[i-1]+one[i])+2*value(i-1,i+1)
        differences[i]=root(v+2*s*s,den)
    differences[0]=2*differences[1]+differences[2]
    differences[M]=2*differences[M-1]+differences[M-2]
    correction=ceildiv(5*md4R,4*M**4)
    er=[ceildiv(max(x,y)+correction,8) for x,y in zip(differences,differences[1:])]
    return matrix,mass,node,er,md2,ds


def verify(row):
    a,b,d,q,k,h,coeff=row
    require(all(type(n)==int for n in [a,b,d,q,k,h]))
    require(1<=k<=3 and 0<q<=12 and abs(h)<=10)
    require(len(coeff)==7 and all(len(c)==21 and all(type(x)==int for x in c) for c in coeff))
    left=[(4-i)*a+i*b for i in range(5)]
    knots=[(max(0,j//4-1),min(M,(j+3)//4+d+1)) for j in left]
    matrix,mass,node,er,md2,ds=residuals(coeff,q,k,h)
    norm=separator_norm(matrix,mass,knots)
    dist=[[max(0,x-u,l-x) for l,u in knots] for x in range(M+1)]
    sep=[prod(t)*R*R//(128**5*norm) for t in dist]
    floor=[T*z//A-ceildiv(T*md2,8*M*M) for z in ds]
    require(min(floor)>0)
    margin=R
    for i in range(M):
        f=[max(u,v) for u,v in zip(dist[i],dist[i+1])]
        extra=ceildiv(sum(prod(t) for t in combinations(f,3))*R*R,M*M*128**3*norm)
        for j in (i,i+1):
            dd=node[j]+er[i]+extra
            t=sep[j]
            # r*dd - r^2*t/2 <= floor[j] for 0<=r<=2.
            loss=2*(dd-t) if dd>=2*t else ceildiv(dd*dd,2*t)
            margin=min(margin,(floor[j]-loss)*R//floor[j])
    return margin


def main():
    rows=json.loads((HERE/"six_run_boxes.json").read_text(encoding="utf8"))
    boxes={tuple(r[:3]) for r in rows}
    require(len(boxes)==len(rows))
    def covered(a,b,d):
        if a>b+d:
            return
        if (a,b,d) in boxes:
            boxes.remove((a,b,d))
            return
        require(d>=2)
        for i,j in product([0,d//2],repeat=2):
            covered(a+i,b+j,d//2)
    covered(0,0,M)
    require(not boxes)
    print("Box sizes and counts:",sorted(Counter(r[2] for r in rows).items()),flush=True)
    result=[(verify(r),r[:3]) for r in rows]
    print("Smallest certified relative slack in units 1e-14; box:",min(result))
    bad=[x for x in result if x[0]<0]
    if bad: print("Failed:",len(bad),bad[:10])
    require(not bad)
    print("Certified for five changes within 1/256 of any progression; loss <= 0.000903.")


if __name__=="__main__":
    main()
