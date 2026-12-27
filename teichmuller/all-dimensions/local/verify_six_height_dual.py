"""Outward certificates for six-height-dual.md. No sampling.

Maximize the kernel over 0 < xi <= cap before bounding the integral.
Each accepted pair (a,m) means a*H(u)+m*u*(1-u) per column.
"""
import argparse
from fractions import Fraction as Q
from functools import lru_cache

from verify_six_height import kernel_and_derivative
from ramp_constants import C, I, SCALE, interval, log_bounds, power, require


P = Q("7.92")
GAMMA = 1-1/P
LEFT, RIGHT = Q(".001"), Q(".90")
RHO = Q(".116")
# cap: cost at m=0, cost at m=.30
BOUNDED = """
2     .508330 .342927
2.5   .534510 .363327
3     .553019 .377245
3.5   .566650 .387101
4     .577003 .394271
5     .591447 .403583
"""
UNIFORM = ((".623", "0"), (".483", ".20"), (".416", ".30"),
           (".2855", ".50"), (".1355", ".75"), ("0", "1"))
OLD = ((".967", "0"), (".928", ".10"), (".890", ".20"), (".854", ".30"))


def constants():
    require(2*C.lo*RHO > Q(".16")*SCALE, "rho <= .116")
    require(RHO/(Q(".5")+RHO) < Q(".19"), "column threshold")
    for x in (Q(".08"), RIGHT):
        require((-x*log_bounds(interval(x))).lo > Q(".09")*SCALE, "middle entropy")
        require(x*(1-x) > Q(".07"), "middle variance")
    require(Q(".19")*3/8 < Q(".09") and Q(".19")/4 < Q(".07"), "middle cutoff")
    require((-log_bounds(1-interval(RIGHT))).hi < 3*RIGHT*SCALE, "entropy ratio")
    require(6*RHO < 1, "middle suffix")
    require(3*Q(".08") < Q(".5")*Q(".92"), "short terminal cap")
    require((-log_bounds(interval(".08"))-1).lo > Q(".84")*SCALE,
            "short entropy derivative")
    require(2*Q(".84")*Q(".508") > 2*RHO, "short derivative")
    require(Q(".92")**8 > Q(".5") and GAMMA*((P+1)/2-1) > 2*RHO,
            "old short derivative")
    require(RHO*(P-1) < Q(".854"), "old middle suffix")
    require(max(Q(".5"), RHO*(P-1)) < Q(".967")*RIGHT, "old long")
    require((-log_bounds(interval(LEFT))).lo > 6*SCALE, "log tail")
    e = (P-1)/(1+GAMMA)
    ratio = interval(e/P)/power(1-interval(LEFT), interval(P-1))
    require((e*power(ratio, interval(GAMMA))).hi < 2*SCALE, "fine K <= 2u(1-u)")


@lru_cache(None)
def auxiliary(cap):
    return power(1+interval(cap), interval(-GAMMA))


@lru_cache(None)
def global_values(lo, hi):
    return kernel_and_derivative(I(lo,hi), P)


@lru_cache(None)
def values(lo, hi, cap):
    u=I(lo,hi)
    if cap is None:
        return global_values(lo, hi)
    r=1-u
    b=power(r,interval(P))
    if cap == 0:
        return GAMMA*r*(1-b), GAMMA*((P+1)*b-1)
    test=1+cap*b-(1+cap)*power(r,interval(P/(1+GAMMA)))
    if test.hi <= 0:
        return global_values(lo, hi)
    common=power(1+cap*b,interval(-GAMMA))
    price=r*(common-auxiliary(cap))
    derivative=auxiliary(cap)+((P-2)*cap*b-1)*common/(1+cap*b)
    if test.lo >= 0:
        return price, derivative
    # Equal values and slopes at the junction.
    other, slope=global_values(lo,hi)
    return hull(price,other),hull(derivative,slope)


def hull(a,b):
    return I(min(a.lo,b.lo),max(a.hi,b.hi))


def margin(l,r,cap,a,m):
    domain=I(interval(l).lo,interval(r).hi)
    mid=interval((l+r)/2)
    _, slope=values(domain.lo,domain.hi,cap)
    point,_=values(mid.lo,mid.hi,cap)
    derivative=-2*a*(1+log_bounds(domain))+2*m*(1-2*domain)-slope
    radius=(r-l)/2
    bound=max(-derivative.lo,derivative.hi)
    gap=-2*a*mid*log_bounds(mid)+2*m*mid*(1-mid)-point
    return (gap-radius*I(bound,bound)).lo


def certify(cap,a,m,refine):
    require(a>=0 and m>=0, "nonnegative coefficients")
    if cap==0:
        require(a>=Q(".854") and a+m>=Q(".967") and 12*a>P-1,
                "old charges")
        require(Q(".19")*GAMMA/2<a*Q(".09")+m*Q(".07"),
                "old middle cutoff")
    else:
        k=Q(1) if cap is None else cap/(1+cap)
        require(Q(".5")<=k<=1 and a+m>=Q(".508"), "fine charges")
        require(RIGHT*(a+m)>max(k/2,3*RHO), "fine long columns")
        require(6*a+m>=1, "fine left tail")
    pending=[(LEFT,RIGHT,0,refine)]
    count=0
    least=SCALE
    while pending:
        l,r,depth,extra=pending.pop()
        low=margin(l,r,cap,a,m)
        if low>0 and extra==0:
            count+=1
            least=min(least,low)
            continue
        require(depth<32, f"failed cap={cap}, a={a}, m={m}, u={l}..{r}")
        mid=(l+r)/2
        extra-=int(low>0)
        pending.extend([(l,mid,depth+1,extra),(mid,r,depth+1,extra)])
    return count,least


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refine",type=int,choices=range(3),default=0)
    refine=parser.parse_args().refine
    constants()
    rows=[]
    for row in BOUNDED.strip().splitlines():
        label,first,last=row.split()
        rows.append((label,Q(label),[(first,"0"),(last,".30")]))
    rows.extend([("all",None,UNIFORM), ("old",Q(0),OLD)])
    total=cases=0
    smallest=SCALE
    for label,cap,pairs in rows:
        checks=[certify(cap,Q(a),Q(m),refine) for a,m in pairs]
        count=sum(n for n,_ in checks)
        minimum=min(g for _,g in checks)
        print(label, "pairs",len(pairs),"intervals",count,
              "minimum gap x1e12 >=",minimum*10**12//SCALE)
        total+=count
        cases+=len(pairs)
        smallest=min(smallest,minimum)
    print("PASS:",cases,"pairs,",total,"closed intervals; minimum gap x1e12 >=",
          smallest*10**12//SCALE)


if __name__=="__main__":
    main()
