"""Fixed masses, one deletion and obstruction to isolated null-vector billing.
Standard library. Integer and rational arithmetic throughout.
"""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from positive_curve import (K,D,M,ERR,T,positive_frame,det,basis,dot,mv,
                          positive_inverse,require)
from verify_groups import adjugate_solve
from verify_deletion import quad,sqroot
from verify_correlation import show

EPS=Q(2,D)
require(M==128 and D==10**38 and ERR*D<T)
NINE=[0,8,25,44,63,83,103,120,128]
EIGHT=[0,11,31,53,75,98,118,128]
# Each row / 10^12 is checked as a dual vector for all 36 seven-subsets.
BETA=[
[-27112528975,16335896825,50128250,362759920,658300790,809705897,731021188,1882054280,969900327],
[-24612560550,15086848805,133152588,418929712,659631174,765134594,651331780,4349282216,-3667811220],
[-21829746201,13678366861,219397474,475142826,656743372,713401357,563491475,6909666705,-8509904203],
[-18792669495,12122740573,307235096,530063225,649141941,654782846,468506508,9514554080,-13468140882],
[-15549629957,10443184487,394748935,582286189,636580024,590032905,367960279,12106862273,-18436704498],
[-12165906084,8672736542,479915253,630492442,619124915,520364862,263913411,14626511536,-23301977919],
[-8717600631,6851232909,560824493,673603823,597173373,447347636,158705176,17017010755,-27954843490],
[-5283311303,5020946149,635889649,710900644,571407750,372733806,54697557,19231621393,-32302593207],
[-1935669659,3221956904,703990650,742072116,542703812,298261861,-45975316,21237591790,-36277535847],
[1265265266,1488363969,764527081,767194347,512016288,225481197,-141594387,23017654952,-39840602846],
]


def reported(label,x):
    show(label,x,x,13)


def signed_matrix(xs):
    return [[Q((-1)**(i+j)*K[a][b],D) for j,b in enumerate(xs)]
            for i,a in enumerate(xs)]


def ray(A,xs):
    # T = fixed injective linear map times these unsigned rows (common scale).
    require(len(xs)==8 and xs==sorted(set(xs)))
    rows=[]
    for x in xs:
        a=min(x,127)
        k=7*(x-a)
        coeff=[basis(k,j) for j in range(8)]
        require(sum(coeff)==5040 and min(coeff)>=0)
        rows.append([dot(coeff,v) for v in zip(*A[a:a+8])])
    vals=[det(rows[:j]+rows[j+1:]) for j in range(8)]
    require(min(vals)>0)
    p=[Q(x,sum(vals)) for x in vals]
    require(sum(p)==1 and all(not dot(col,[(-1)**j*t for j,t in enumerate(p)])
                              for col in zip(*rows)))
    print("  null ray x 10^9 (floor):",*[int(10**9*t) for t in p])
    return p


def norm_bounds(h,p):
    mass=sum(map(abs,p))
    approx=quad(h,p)
    return sqroot(approx-EPS*mass**2),sqroot(approx+EPS*mass**2,True)


def pair_matrices(H):
    n=len(H)
    def inv(delta):
        return positive_inverse([[x+delta*int(i==j) for j,x in enumerate(row)]
                                 for i,row in enumerate(H)])
    lo=inv(n*EPS)
    hi=inv(-n*EPS)
    qerr=max(hi[i][i]-lo[i][i] for i in range(n))
    require(qerr>=0)
    def matrix(up):
        z=hi if up else lo
        d=[sqroot(z[i][i],up) for i in range(n)]
        return [[d[i]*d[j]-lo[i][j]+(qerr if up else -qerr) for j in range(n)]
                for i in range(n)]
    lower,upper=matrix(False),matrix(True)
    require(lower[0][-1]>0)
    return lower,upper


def pair_exact(H,p):
    # A maximizing w has positive entries only at the two ends.
    lo,hi=pair_matrices(H)
    dlow=lo[0][-1]/(2*p[0]*p[-1])
    dhigh=hi[0][-1]/(2*p[0]*p[-1])
    for i in range(1,len(H)-1):
        require(hi[i][0]/(2*p[0])+hi[i][-1]/(2*p[-1])<dlow*p[i])
    a,b=norm_bounds(H,p)
    return sqroot(a*a+1/dhigh),sqroot(b*b+1/dlow,True)


def eight(A):
    print("Eight nodes t=128(x-1):",EIGHT)
    H=signed_matrix(EIGHT)
    r=ray(A,EIGHT)
    a=Q(999,1000)
    z=[1-a]+[Q(0)]*7
    p=[a*x+y for x,y in zip(r,z)]
    cl,ch=pair_exact(H,r)
    pl,ph=pair_exact(H,p)
    zl,zh=norm_bounds(H,z)
    fl,fh=norm_bounds(H,p)
    show("  C7(r)",cl,ch,13)
    show("  ||Up||",fl,fh,13)
    show("  isolated loss",a*cl+zl-fh,a*ch+zh-fl,13)
    show("  true loss",pl-fh,ph-fl,13)
    require(a*cl+zl-fh>Q(14,10000) and ph-fl<Q(5,10000))


def nine(A):
    print("Nine nodes t=128(x-1):",NINE)
    H=signed_matrix(NINE)
    L=ray(A,NINE[:-1])+[Q(0)]
    R=[Q(0)]+ray(A,NINE[1:])
    radius_low=Q(330,100000)
    radius_high=Q(340,100000)
    mass_cap=Q(1,400)
    # There is a whole class: rho*e5/||u5|| is feasible for any allowed rho.
    require(mass_cap*sqroot(H[4][4]-EPS)>radius_high)
    hmax=max(abs(x) for v in (L,R) for x in mv(H,v))+EPS
    fmax=max(norm_bounds(H,v)[1] for v in (L,R))
    true_low=sqroot(radius_low**2-2*mass_cap*hmax)
    true_high=sqroot(radius_high**2+fmax*fmax+2*mass_cap*hmax,True)
    reported("  max absolute cross inner product upper",hmax)
    reported("  raw combined norm upper",true_high)
    require(true_high<Q(3528733589,10**12))
    # Every z is nonnegative and supported in positions 2,...,8.
    # Split each z+ray by its corresponding pair of endpoints.
    HL=[row[:8] for row in H[:8]]
    HR=[row[1:] for row in H[1:]]
    varL=2*L[0]*(L[7]+mass_cap)/pair_matrices(HL)[0][0][-1]
    varR=2*(R[1]+mass_cap)*R[-1]/pair_matrices(HR)[0][0][-1]
    diameter=norm_bounds(H,[a-b for a,b in zip(L,R)])[1]
    loss_upper=(max(varL,varR)+diameter**2/4)/(2*true_low)
    reported("  true loss upper",loss_upper)
    require(loss_upper<Q(21,100000))
    require(len(BETA)==10)
    count=0
    lows=[]
    for k,beta in enumerate(BETA):
        require(len(beta)==9)
        scale=D//10**24
        require(scale*10**24==D)
        W=[[int(D*H[i][j])-14*int(i==j)-scale*x*y
            for j,y in enumerate(beta)] for i,x in enumerate(beta)]
        for J in combinations(range(9),7):
            adjugate_solve([[W[i][j] for j in J] for i in J],[[1] for i in J])
            count+=1
        values=[]
        for j in (k,k+1):
            a=Q(j,10)
            v=[a*x+(1-a)*y for x,y in zip(L,R)]
            # beta.v lower bounds C7(v) for every mixture. The RHS
            # subtracted here is convex in the mixing parameter.
            increase=(quad(H,v)+EPS+2*mass_cap*hmax)/(2*radius_low)
            values.append((dot(beta,v)/10**12-increase)/(1+mass_cap))
        lows.append(min(values))
    print("  PSD checks:",count)
    print("  isolated lower bounds on the ten cells x 10^9 (floor):",
          *[int(10**9*x) for x in lows])
    reported("  uniform isolated loss lower",min(lows))
    require(min(lows)>Q(1001,10**6))


if __name__=='__main__':
    frame=positive_frame()
    eight(frame)
    nine(frame)
