"""Outward interval proof for seven-next.md. No sampling, no external packages."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "finite-threshold"))
from ramp_constants import C, I, SCALE, interval, log_bounds, power, require

P = I(interval("7.140").lo, interval("7.141").hi)
GAMMA = 1-1/P
F = Q("1.776")
ALPHA = Q(".70")
PAYMENT = Q("11.14")
OVERLAP = 12*C
RHO = 1/OVERLAP
ENTROPY = Q(".90")
START = Q("2.65")
# Each row (b0,b1) is a closed subinterval. eta=0 encodes infinity.
BREAKS = tuple(map(Q, "0 .30 .50 .60 .70 .75 .80 .85 .875 .90 .925 .95 .975 1".split()))
CHOICES = tuple(map(Q, "0 .55 .60 .63 .64 .65 .66 .67 .68 .70 .73 .76 .80 .85 .90 1 .635 .645 .655 .665 .675 .685 .625 .615 .58".split()))


def constants():
    share = (power((OVERLAP+2)/PAYMENT,P)+power(OVERLAP/PAYMENT,P)-power(1/interval(PAYMENT),P))
    require(OVERLAP.lo > 8*SCALE and (share-ALPHA).lo > 0, "physical endpoint")
    require(F==1+Q(".776") and 0<ALPHA<1, "parameters")
    require(Q(".876562380")*Q("6.141")/6 < ENTROPY, "height loss")
    require(BREAKS[0]==0 and BREAKS[-1]==1 and
            all(l<r for l,r in zip(BREAKS,BREAKS[1:])), "b cover")
    require((GAMMA-Q(".85")).lo>0 and (GAMMA-Q(".86")).hi<0, "gamma")
    print("admissible share x 1e-12 >=",share.lo*10**12//SCALE)


def tail():
    # z >= 20, eta=.55. The left branch uses E=0, right uses E=.18(1-b).
    eta=Q(".55")
    require(6<eta*PAYMENT< Q("6.2") and (Q("6.2")/20)**7<Q(".001"),"tail x")
    require(20**7>10**6,"tail tau")
    X=Q("1.001")
    require(1/(1+Q(".001"))>Q(".998"),"Y, D")
    h=X/(Q(".85")*20)
    a,L,N,D=map(Q,(".89",".88",".46",".998"))
    require(1-F*h>a and 1-Q(9,8)*F*h>L and
            L-ENTROPY*ALPHA*PAYMENT*h>N,"tail coefficients")
    # For 0<b<=1/2: max at endpoints of the affine branch, b=0 for the cap;
    # logarithmic branch increases up to 1/2. 2 L(a+D/2) > F u D /2.
    require(2*L*(a+D/2)>F*X,"small-b monotonicity")
    require((F*(1+a)*log_bounds(interval((1+a)/a))-8*N).hi<0 and
            2*F*(1-D/2)/(a+D/2)<4*L,"affine and capped")
    require((F*(1+a)*log_bounds(interval((1+a)/(a+D/2)))-2*L*C).hi<0,"small b")
    e=Q(".18")
    require((interval(min(L,2*N))-4*RHO*C-(1+2*RHO)*e).lo>0,"good-only")
    require((a*log_bounds(1+interval(D/2)/a)).lo>interval(e/2).hi,"zero endpoint")
    g=Q(".095")
    require(e/F*(1-e/(2*F*a))>g,"good credit")
    require(2*L*(a+D)>2*F*(X-g),"large-b monotonicity")
    require(1-eta/(ALPHA*6**7*D)>Q(".999"),"s")
    require(ALPHA*Q(".86")*Q(".001")/(1+a)<Q(".01"),"k/u")
    require(F*eta*Q(".86")<Q(".999")*Q(".99"),"tail b=1")
    print("z>=20: PASS")


@lru_cache(maxsize=50000)
def base(zl,zr):
    z=I(interval(zl).lo,interval(zr).hi)
    t=power(1/z,P)
    X=power(1+t,GAMMA)
    h=(X/z-t)/GAMMA
    a=(1-F*h).low()
    L=(1-Q(9,8)*F*h).low()
    return z,t,X,a,L


@lru_cache(maxsize=80000)
def coefficients(zl,zr,eta):
    z,t,X,a,L=base(zl,zr)
    if not eta:
        h2=interval(0)
        D=(1-ALPHA)*X
        s=ALPHA*PAYMENT*X/z-t
    else:
        x=power((eta*PAYMENT)/z,P)
        R=power(1+1/x,-GAMMA)
        h2=ALPHA*PAYMENT*(1-R)*X/(GAMMA*z)
        D=X*(1-ALPHA+ALPHA/power(1+x,GAMMA))
        # For fixed gamma, x/(1+x)^gamma is increasing.
        s=ALPHA*X*x.low()/(eta*power(1+x.low(),GAMMA))-t
    N=(L-ENTROPY*h2).low()
    D=D.low()
    if min(a.lo,L.lo,N.lo,D.lo,s.lo)<=0:
        return None
    return a,D,L,N,s.lo


@lru_cache(None)
def log_point(b):
    return log_bounds(interval(b))


def maximum_log(a,D,L,g,l,r):
    """Fu log(u/(a+g+(D-g)b))+2L log b, maximum for l<=b<=r."""
    u=1+a
    w=F*u
    require((w-2*L).lo>0,"derivative sign")
    num=2*L*(a+g)
    den=(w-2*L)*(D-g)
    if (num-den*r).lo>=0:
        b=interval(r)
    elif (num-den*l).hi<=0 and l:
        b=interval(l)
    else:
        require(den.lo>0,"stationary point")
        root=num/den
        b=I(max(interval(l).lo,min(interval(r).lo,root.lo)),
            max(interval(l).hi,min(interval(r).hi,root.hi)))
    return (w*log_bounds(u/(a+g+(D-g)*b))+2*L*log_bounds(b)).hi


def margin(params,l,r):
    a,D,L,N,s=params
    u=1+a
    w=F*u
    # First try the original adaptive entropy bound, with no good-row credit.
    first=w*log_bounds(u/(a+D*l))
    last=w*log_bounds(u/(a+D*r))
    coarse=max((first-OVERLAP*N).hi,(first-OVERLAP*L*(1-l)).hi,
               (last-OVERLAP*L*(1-r)).hi,0)
    if coarse<s:
        coarse=max(coarse,maximum_log(a,D,L,interval(0),l,r))
        if coarse<s:
            return s-coarse,False
    if not l:
        return None
    # E=e(1-b); use the certified lower L,N in both independent budgets.
    limit=min(L.lo,(N/(1-l)).lo)
    pool=I(limit,limit)+2*RHO*L*log_point(l)/(1-l)
    if pool.lo<=0:
        return None
    e0=min((pool/(1+2*RHO)).lo,(a*F).lo,
           (a*log_bounds(1+D*l/a)/(1-l)).lo)
    if e0<=0:
        return None
    e=I(e0,e0)
    g=(e/F*(1-e/(2*F*a))).low()
    require(g.lo>0,"good-row credit")
    cost=max(0,maximum_log(a,D,L,g,l,r))
    if s>cost:
        return s-cost,True
    return None


def cover(l,r,refine):
    count=depth=0
    minimum=10*SCALE
    usage=Counter()
    stack=[(START,Q(20),0,refine,None)]
    previous=None
    while stack:
        zl,zr,level,extra,preferred=stack.pop()
        accepted=None
        for eta in dict.fromkeys((preferred,previous)+CHOICES):
            if eta is None:
                continue
            params=coefficients(zl,zr,eta)
            if params is None:
                continue
            good=margin(params,l,r)
            if good:
                accepted=(eta,good)
                break
        if accepted is not None and not extra:
            previous,(gap,improved)=accepted
            minimum=min(minimum,gap)
            count+=1
            depth=max(depth,level)
            usage[improved]+=1
            continue
        require(level<24, f"unproved l={l},r={r}, z={zl}..{zr}")
        if accepted is not None:
            preferred=accepted[0]
            extra-=1
        mid=(zl+zr)/2
        stack.extend([(mid,zr,level+1,extra,preferred),(zl,mid,level+1,extra,preferred)])
    print(l,r,count,"depth",depth,"with credit",usage[True],"margin x 1e-12 >=",minimum*10**12//SCALE,flush=True)
    return count,minimum


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refine",type=int,choices=(0,1,2),default=0)
    refine=parser.parse_args().refine
    constants()
    tail()
    rows=[cover(l,r,refine) for l,r in zip(BREAKS,BREAKS[1:])]
    print("PASS: all z >= 2.65;",sum(n for n,_ in rows),"boxes;",
          "minimum gap x 1e-12 >=",min(m for _,m in rows)*10**12//SCALE)


if __name__=="__main__":
    main()
