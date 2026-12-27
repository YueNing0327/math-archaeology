"""Exact outward certificates for six-small.md (infinite scale)."""
from fractions import Fraction as Q
from functools import lru_cache
from argparse import ArgumentParser
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]/"finite-threshold"))
from ramp_constants import C, I, SCALE, interval, log_bounds, power, exp_point, require
from verify_six_small_geometry import geo as negative
from verify_six_small_positive import geo as positive

P = I(interval("7.91633").lo, interval("7.916331").hi)
GAMMA = 1-1/P
ALPHA, PAYMENT = Q(".65"), Q("11.70")
M, D = Q("1.0472"), Q(".157")
F = 1+M
CAP, SMALL = Q("8.69"), Q(".015")
BREAKS = tuple(map(Q, "2 2.25 2.6 3 4 5 6 8 10 13 18".split()))
GRID = tuple(Q(j,8) for j in range(9))+(M,)
MESH = 10**10


def down(v):
    return Q(v.lo*MESH//SCALE, MESH)


def up(v):
    return -down(-v)


@lru_cache(maxsize=200000)
def log(x):
    return up(log_bounds(interval(x)))


def exp(x):
    return I(exp_point(x.lo).lo, exp_point(x.hi).hi)


def constants():
    require((C-Q(".6931")).lo>0 and (C-Q(".6932")).hi<0, "log two")
    a0=2*C/D
    require(a0.hi<9*SCALE and (a0*(1-SMALL)-CAP).lo>0, "cap")
    require((a0*(1-SMALL)+2*log_bounds(interval(SMALL))).lo>0, "split")
    require(0<ALPHA<1 and M>1 and P.lo>7*SCALE and P.hi<8*SCALE, "parameters")
    require((ALPHA*PAYMENT-1)>6 and D<Q(".16"), "payment")
    require(Q(1,8)/(2*Q(8,7)**2)>Q(1,24) and Q(".75")**7<Q(1,7), "tail")
    require(log(F)<1 and Q("1.86")*M<2 and F<Q("2.05"), "price")
    require((1+Q('.6932')+D)*M<2 and 2*C.hi<14*SCALE//10, 'price range')
    require(29*Q(1,7)+Q(3,10)*log(13*7)<6, "tiny z")
    require(Q(1,8)**2/8<Q(".002"), "positive slope interpolation")
    require(BREAKS[0]==2 and 10 in BREAKS and all(l<r for l,r in zip(BREAKS,BREAKS[1:])),
            "k cover")


def k_endpoints():
    for l,r in zip(BREAKS, BREAKS[1:]):
        c = (l+r)/2
        ell = log_bounds(interval(1-1/c))+2*C/c
        slope = ell+1/c-2*C*(c-1)/(c*c)
        factor = exp(-2*C/c)
        for k in (l,r):
            stretch = down(factor*(c+(1+2*C/c)*(k-c)))
            shear = up((c-1)*ell+slope*(k-c))
            require(stretch>0, "positive tangent")
            yield k,stretch,shear,False
    k=BREAKS[-1]
    yield k,down(k*exp(-2*C/k)),up(2*C-1),True


def height(l,r):
    z=I(interval(l).lo,interval(r).hi)
    V=power(z,P)
    def secant(x,g):
        return (power(1+x,g)-1)/(x*g)
    h=I(secant(V.high(),GAMMA.low()).lo,secant(V.low(),GAMMA.high()).hi)
    inv=1/h-1
    require(inv.lo>0, "g positive")
    D0=down((1-ALPHA)*power(1+1/V,GAMMA))
    income=down(ALPHA*PAYMENT*GAMMA+(ALPHA*PAYMENT-1)*GAMMA/
                (power(1+V,GAMMA)-1))
    return (down(inv),up(inv)),D0,income


@lru_cache(None)
def geometric(n,band,m,R):
    def cost(j):
        if m is None:
            return negative(j,R,band)
        return positive(j,R,band,m)+Q(".002")
    i,j=(0,1) if n<=1 else (1,9)
    return ((j-n)*cost(i)+(n-i)*cost(j))/(j-i)


@lru_cache(None)
def penalty(R,den):
    if R <= D*den:
        return R*log(D)
    return D*den+R*(log(R/den)-1)


LOG_F_LO = down(log_bounds(interval(F)))
LOG_F_HI = log(F)
TWO_C_HI = up(2*C)


@lru_cache(maxsize=100000)
def label(k,K,tail,g,w):
    # x log x at zero is understood by continuity.
    first = k*g+w
    last = k*g*F+w
    require(first>=0 and last>0, "label dual")
    t1 = first*log(first/(g*K)) if first else 0
    t2 = last*log(last/(g*K))-k*g*F*LOG_F_LO
    val = max(t1,t2)-w
    if tail:
        val = max(val,TWO_C_HI*g,
                  TWO_C_HI*F*g+w*(LOG_F_HI if w>=0 else LOG_F_LO))
    return val


@lru_cache(maxsize=100000)
def balance(k,K,tail,g,projection,R,v,mode):
    if mode:
        return label(k,K,tail,g,v+R)-g*CAP+R*log(SMALL)
    # A short menu of multipliers: q=2g, or the exponential critical price.
    critical = (projection*(k*F*g+v)-R*g)/(g+projection)
    q = max(Q(0),min(2*g,critical))
    def cost(y):
        t=y+R
        return label(k,K,tail,g,v-y)+(t*(log(t/(K*projection))-1) if t else 0)
    return min(cost(2*g),cost(q))


def margin(g,projection,income):
    worst = Q(-100)
    for k,K,W,tail in k_endpoints():
        for n in (min(k-1,Q(9)),Q(0)):
            for m in (None,)+GRID:
                for band in (0,1,2):
                    choices = (Q(0),) if band==0 else (
                        (Q(0),Q(1,2),Q(1),Q(3,2),Q(2)) if m is None else (Q(0),Q(1)))
                    for mode in (False,True):
                        def estimate(R):
                            v = Q(0) if m is None else 1-R+m
                            return (geometric(n,band,m,R)+penalty(R,(1+n)*g)
                                    +balance(k,K,tail,g,projection,R,v,mode))
                        excess = 2+D+F*W-income+min(map(estimate,choices))
                        if excess>worst:
                            worst=excess
                            why=(k,n,m,band,mode,tail)
                        if excess>=0:
                            raise ArithmeticError(f"unverified {why}: excess={excess}")
    return -worst

HEIGHTS = tuple(map(Q, ".75 1 1.10 1.15 1.18 1.21 1.23 1.25 1.27 1.29 1.31 1.33 1.35 1.37 1.40 1.43 1.46 1.5 1.55 1.65 1.9 2.2 2.5 2.78".split()))


def verify(refine):
    constants()
    require(HEIGHTS[0]==Q(".75") and HEIGHTS[-1]==Q("2.78")
            and all(l<r for l,r in zip(HEIGHTS,HEIGHTS[1:])), "z cover")
    width=2**refine
    worst = Q(100)
    count = 0
    for l,r in zip(HEIGHTS,HEIGHTS[1:]):
        for i in range(width):
            gs,proj,income=height(l+(r-l)*i/width,l+(r-l)*(i+1)/width)
            for g in gs:
                require(g>0 and proj>0, "positive budget")
                worst=min(worst,margin(g,(1+g)*proj,income))
            count+=1
    require(worst>0, "strict gap")
    print("PASS: z<=.75, then", count, "closed z slabs through 2.78")
    print("k slabs",len(BREAKS)-1,"plus tail; excess upper bound x1e-12 <=",
          -(worst*10**12//1))
    print("Verify the old-slope and both geometry certificates separately.")


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--refine",type=int,choices=range(3),default=0)
    verify(parser.parse_args().refine)
