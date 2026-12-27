"""Outward interval certificate for six-large.md. Floats only rank strategies."""
import argparse
import math
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"finite-threshold"))
from ramp_constants import C, I, SCALE, interval, log_bounds, power, require

F=Q("2.0472")
ALPHA=Q(".65")
PAYMENT=Q("11.70")
DPRICE=Q(".157")
START=Q("2.78")
TAIL=Q(20)
PMIN,PMAX=Q("7.91633"),Q("7.916331")
P=I(interval(PMIN).lo,interval(PMAX).hi)
GAMMA=1-1/P
OVERLAP=2*C/DPRICE
RHO=1/OVERLAP
LIMIT=Q(".30")
KERNELS=tuple(tuple(map(Q,row)) for row in (
    ("2",".509",".55"),("2.5",".535",".57"),("3",".554",".58"),
    ("3.5",".570",".58"),("4",".580",".59"),("5",".595",".61")))
GENERAL=(Q(".623"),Q(".69"))
OLD=(Q(".974"),Q(".4"))
ETAS=tuple(Q(i,200) for i in [0,*range(88,123),126,130,140,150,160,180,200])
OPTIONS=[(Q(0),Q(".115"))]+[(Q(i,100),Q(i,100)) for i in range(0,33,2)]
BREAKS=tuple(map(Q,(
    "0 .0125 .025 .0375 .05 .0625 .075 .10 .125 .15 .20 .30 .40 .50 .60 .70 "
    ".75 .80 .825 .85 .8625 .875 .8875 .90 .9125 .925 .9375 .95 .9625 .975 1"
).split()))


def constants():
    share=power((OVERLAP+2)/PAYMENT,P)+power(OVERLAP/PAYMENT,P)-power(1/interval(PAYMENT),P)
    require((share-ALPHA).lo>0,"uniform endpoint share")
    require(PMIN>7 and PMAX<Q("7.92") and (GAMMA-Q(".87")).lo>0 and
            (GAMMA-Q(".875")).hi<0,"exponent")
    require((RHO-Q(".114")).hi<0 and OVERLAP.lo>8*SCALE,"overlap")
    require((interval(F)-1-log_bounds(interval(F))).lo>interval(".32").hi,"max correction")
    require((interval(Q(25,16))-1-log_bounds(interval(Q(25,16)))).lo>interval(".115").hi,
            "good-exclusive correction")
    require(F-Q(25,16)>Q(".46"),"good-exclusive threshold")
    require(BREAKS[0]==0 and BREAKS[-1]==1 and
            all(l<r for l,r in zip(BREAKS,BREAKS[1:])),"proportion cover")
    require(all((not e) or PAYMENT*e>3 for e in ETAS) and
            START**-7+Q(1,3)**7<ALPHA,"D<=1")
    require((1-ALPHA)*(1+START**-7)<1,"D at infinity")
    print("payment share x1e-12 >=",share.lo*10**12//SCALE)


def tail():
    eta=Q(".48")
    require(3<eta*PAYMENT<6 and (Q(6)/20)**7<Q(".001") and 20**7>10**6,"tail x")
    X=Q("1.001")
    a,a0,L,N,D=map(Q,(".94",".87",".865",".62",".998"))
    h=X/(TAIL*Q(".87"))
    require(1-h>a and 1-F*h>a0 and 1-Q("1.114")*F*h>L and
            L-GENERAL[0]*ALPHA*PAYMENT*X/TAIL>N,"tail lower bounds")
    require(1/X>D,"tail D")
    require((F*(1+a)*log_bounds(interval((1+a)/a))-8*N).hi<0 and
            2*F*(1-D/2)/(a+D/2)<4*L,"tail capped and affine")
    require(2*L*(a+D/2)>F and
            (F*(1+a)*log_bounds(interval((1+a)/(a+D/2)))-2*L*C).hi<0,"tail small-b log")
    J,e,g=map(Q,(".936",".38",".166"))
    require((interval(J-L)*2*C-Q(".10")).hi<0 and
            (interval(min(L,2*N))-4*RHO*J*C-(1+2*RHO)*e).lo>0,"P and J")
    require(e<F*a and (a0*log_bounds(1+interval(D/2)/a0)).lo>interval((e+Q(".10"))/2).hi,
            "zero endpoint")
    require(e/F*(1-e/(2*F*a))>g and 2*J*(a+D)>2*F*(1-g),"large b")
    require(1-eta/(ALPHA*3**7*D)>Q(".999") and
            ALPHA*Q(".875")*Q(".001")/(1+a)<Q(".01") and
            F*eta*Q(".875")<Q(".999")*Q(".99"),"b=1")
    print("z>=20: PASS")


@lru_cache(maxsize=20000)
def base(zl,zr):
    z=I(interval(zl).lo,interval(zr).hi)
    tau=power(1/z,P)
    X=power(1+tau,GAMMA)
    h=(X/z-tau)/GAMMA
    return z,tau,X,(1-h).low(),(1-F*h).low(),(1-(1+RHO)*F*h).low()


@lru_cache(maxsize=60000)
def coeff(zl,zr,eta):
    z,tau,X,a,a0,L=base(zl,zr)
    T=ALPHA*PAYMENT*X/z
    if not eta:
        D=(1-ALPHA)*X
        s=T-tau
        fees=[]
    else:
        x=power((eta*PAYMENT)/z,P)
        h2=T*(1-power(1+1/x,-GAMMA))/GAMMA
        D=X*(1-ALPHA+ALPHA/power(1+x,GAMMA))
        s=ALPHA*X*x.low()/(eta*power(1+x.low(),GAMMA))-tau
        fees=[(GENERAL,T),(OLD,h2)]
        for cap,c,v in KERNELS:
            if (cap*x-1).lo>=0:
                fees.append(((c,v),T))
                break
    return a,a0,L,D.low(),s.lo,fees


def kernel_budget(L,fees,variance):
    if not fees:
        return L
    def rebate(data):
        (c,v),scale=data
        # q = min(.30,variance/scale). The minimum is bounded from below.
        offered=min((LIMIT*scale).lo,interval(variance).lo)
        return (L-c*scale+v*I(offered,offered)).lo
    n=max(map(rebate,fees))
    return I(n,n)


@lru_cache(None)
def fixedlog(b):
    return log_bounds(interval(b))


def maximum(a,D,L,J,N,credit,l,r,factor):
    u=1+a
    w=factor*u
    def cost(b):
        return w*log_bounds(u/(a+credit+(D-credit)*b))
    value=0
    if not credit.hi:
        first=cost(l)
        value=max(value,(first-OVERLAP*N).hi,(first-OVERLAP*L*(1-l)).hi,
                  (cost(r)-OVERLAP*L*(1-r)).hi)
    num=2*J*(a+credit)
    den=(w-2*J)*(D-credit)
    if (D-credit).hi<=0 or (w-2*J).hi<=0 or (num-den*r).lo>=0:
        opt=interval(r)
    elif (num-den*l).hi<=0 and l:
        opt=interval(l)
    else:
        require(den.lo>0,"log stationary denominator")
        b=num/den
        opt=I(max(interval(l).lo,min(interval(r).lo,b.lo)),
              max(interval(l).hi,min(interval(r).hi,b.hi)))
    return max(value,(cost(opt)+2*J*log_bounds(opt)).hi)


def margin(zl,zr,l,r,witness):
    eta,(md,mg)=witness
    a,a0,L,D,s,fees=coeff(zl,zr,eta)
    N=kernel_budget(L,fees,l*md)
    if min(a.lo,a0.lo,L.lo,D.lo,s,N.lo)<=0:
        return None
    if not l and mg:
        return None
    J=(L+mg*(1-l)/(-fixedlog(l))).low() if mg else L
    e0=interval(0)
    if l:
        amount=a0*log_bounds(1+D*l/a0)-mg*(1-l)-md*l
        if amount.lo<0:
            return None
        pool=min(L.lo,(N/(1-l)).lo)
        allowed=(I(pool,pool)+2*RHO*J*fixedlog(l)/(1-l))/(1+2*RHO)
        best=max(0,min((amount/(1-l)).lo,(F*a).lo,allowed.lo))
        e0=I(best,best)
    t=r*e0/(a*F)
    credit=(e0/F*(1-t/2+t*t/6-t*t*t/24)).low()
    require(0<=credit.lo<=SCALE//2,"credit bounds")
    first=maximum(a,D,L,J,N,credit,l,r,F)
    second=0 if not md else maximum(a,D,L,J,N,credit,l,r,Q(1))+interval(2*md).hi
    return s-max(first,second)


# These floats only propose parameters for a box. Certification above
# recomputes every bound using integer intervals and rational witnesses.
f,rho,alpha,pay,p = map(float,(F,DPRICE/(2*Q(".693147")),ALPHA,PAYMENT,PMAX))
theta=1-1/p
proposals=[(float(eta),eta) for eta in ETAS]
modes=[(float(md),float(mg),(md,mg)) for md,mg in OPTIONS]
thresholds=[(float(k),float(c),float(v)) for k,c,v in KERNELS]


@lru_cache(maxsize=50000)
def estimates(z):
    t=z**-p
    X=(1+t)**theta
    h=(X/z-t)/theta
    T=alpha*pay*X/z
    rows=[]
    for e,eta in proposals:
        if eta:
            x=(pay*e/z)**p
            D=X*(1-alpha+alpha/(1+x)**theta)
            s=alpha*x*X/(e*(1+x)**theta)-t
            h2=T*(1-(1+1/x)**-theta)/theta
            c,v=.623,.69
            for k,cp,vp in thresholds:
                if x*k>=1.0005:
                    c,v=cp,vp
                    break
        else:
            D,s,h2,c,v=X*(1-alpha),T-t,0,0,0
        rows.append((eta,D,s,h2,c,v))
    return 1-h,1-f*h,1-(1+rho)*f*h,T,rows


def suggest(z,l0,r0):
    a,a0,L,T,rows=estimates(z)
    u=1+a
    l,r=float(l0),float(r0)
    k=(1-l)/-math.log(l) if l else 0.
    best=-100.
    answer=None
    for eta,D,s,h2,c,v in rows:
        maximum_fee=a0*math.log1p(D*l/a0)
        for md,mg,mode in modes:
            cost=mg*(1-l)+md*l
            if cost>maximum_fee:
                continue
            n=L-max(0.,min(c*T-v*min(.3*T,l*md),.974*h2-.4*min(.3*h2,l*md)))
            if n<=0:
                continue
            J=L+mg*k
            e=max(0.,min((maximum_fee-cost)/(1-l),f*a,
                   (min(L,n/(1-l))-2*rho*J/k)/(1+2*rho))) if l else 0.
            t=r*e/(a*f)
            credit=e/f*(1-t/2+t*t/6-t*t*t/24)
            def branch(w):
                d=D-credit
                def base(b):return w*math.log(u/(a+credit+d*b))
                b=r if w<=2*J or d<=0 else min(r,max(l,2*J*(a+credit)/(d*(w-2*J))))
                value=base(b)+2*J*math.log(b)
                if not credit:
                    value=max(value,base(l)-min(n,L*(1-l))/rho,base(r)-L*(1-r)/rho)
                return max(0.,value)
            score=min(s-max(branch(u*f),2*md+branch(u) if md else 0.),n)
            if score>best:
                answer=eta,mode
                best=score
    return answer


def cover(l,r,refine):
    rows=depth=0
    minimum=SCALE*100
    previous=None
    stack=[(START,TAIL,0,refine,None)]
    while stack:
        zl,zr,level,extra,preferred=stack.pop()
        mid=(zl+zr)/2
        gap=None
        for trial in (preferred,previous,None):
            witness=suggest(float(mid),l,r) if trial is None else trial
            if witness is None:
                continue
            gap=margin(zl,zr,l,r,witness)
            if gap is not None and gap>0:
                break
        good=gap is not None and gap>0
        if good and not extra:
            previous=witness
            minimum=min(minimum,gap)
            rows+=1
            depth=max(depth,level)
            continue
        require(level<23, f"uncovered b={l}..{r} z={zl}..{zr}, strategy {witness}")
        if good:
            extra-=1
            preferred=witness
        stack.extend([(mid,zr,level+1,extra,preferred),(zl,mid,level+1,extra,preferred)])
    print(l,r,rows,"depth",depth,"minimum gap x1e-12",minimum*10**12//SCALE,flush=True)
    return rows,minimum


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refine",type=int,choices=(0,1,2),default=0)
    args=parser.parse_args()
    constants()
    tail()
    results=[cover(l,r,args.refine) for l,r in zip(BREAKS,BREAKS[1:])]
    print("PASS: large z;",sum(row[0] for row in results),"closed boxes; minimum x1e-12",
          min(row[1] for row in results)*10**12//SCALE)


if __name__=="__main__":
    main()
