"""Outward rational certificates for lower.md; standard library only."""
from fractions import Fraction as Q
from pathlib import Path
from functools import lru_cache
import argparse
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "finite-threshold"))
from ramp_constants import C, I, SCALE, interval, log_bounds, power, require

ALPHA = Q(21, 50)
LIP = Q(213, 1000)
FACTOR = 1 + LIP
CURVATURE = Q(23, 200)
START = Q(9, 20)
G = Q(463, 563)
STRETCH = 12*C


def box(a,b):
    return I(interval(a).lo, interval(b).hi)


def closed(start, end, test, refine, label):
    stack = [(start,end,0,refine)]
    low = {}
    n = depth = 0
    while stack:
        left,right,level,extra = stack.pop()
        margins = test(left,right)
        good = bool(margins) and all(v.lo > 0 for v in margins.values())
        if good and extra == 0:
            for key, value in margins.items():
                low[key] = min(low.get(key,value.lo), value.lo)
            n += 1
            depth = max(level,depth)
            continue
        require(level < 32, f"Uncertified: {label} {left}..{right} {margins}")
        mid = (left+right)/2
        unspent = extra-int(good)
        stack.extend(((left,mid,level+1,unspent), (mid,right,level+1,unspent)))
    return n,depth,low


def show(label, checked):
    leaves,depth,low = checked
    print(label, "slabs", leaves, "max depth", depth,
          "lower bounds x 10^-12", {k:v*10**12//SCALE for k,v in low.items()})


def derivative(left,right):
    # beta in [1/10, 1). beta >= .75 leaves no negative correction.
    b = box(left,right)
    h = interval(1)
    xi = min(C.hi, ((1-b)/(6*b)).hi)
    xi = I(xi,xi)
    t = -log_bounds(b)+xi
    slope = min(interval(LIP).hi, max(0,(CURVATURE*(t-START)).hi))
    return {"reserve": b-1-log_bounds(b)-(h+xi)*I(slope,slope)}


@lru_cache(None)
def powered(x):
    return power(1+interval(x),interval(G))


def endpoint(left,right):
    # x=(12 log 2 / z)^p. For z>=4, u>=8/5. Concavity controls x -> 0.
    upper = powered(right)
    slope = interval(G) if not left else (powered(left)-1)/left
    den = 1-upper/(ALPHA*8**5)
    v = ALPHA*(1-1/upper)*Q(5,8)
    log_ratio = 1+v/2+v*v/(3*(1-v))
    return {"denominator":den,"normalized":den-FACTOR*slope*log_ratio}


def height(left,right,p,early):
    z = box(left,right)
    gamma = 1-1/p
    t = power(1/z,p)
    x = power(STRETCH/z,p)
    X = power(1+t,gamma)
    Y = power((1+t)/(1+x),gamma)
    R = power(1+1/x,-gamma)
    h = (X/z-t)/gamma
    h2 = ALPHA*STRETCH*(1-R)*X/(gamma*z)
    D = (1-ALPHA)*X + ALPHA*Y
    a = 1-FACTOR*h
    M = 1-Q(9,8)*FACTOR*h-Q(39,50)*h2
    u = a+1
    s = ALPHA*x*Y-t
    checks = dict(a=a,M=M,D=D)
    if min(a.lo,D.lo,M.lo)<=0:
        return None
    if early:
        # On [2.4,4], envelope the entire b interval, not just b=1.
        A,D0,B,W = a.low(),D.low(),M.low(),u.high()
        def cost(b):
            return FACTOR*W*log_bounds(W/(A+D0*b))
        affine = max((cost(0)-B*STRETCH).hi,cost(1).hi)
        if (FACTOR*W-2*B).lo <= 0:
            return None
        b = 2*B*A/((FACTOR*W-2*B)*D0)
        b = I(min(b.lo,SCALE),min(b.hi,SCALE))
        log_cost = (cost(b)+2*B*log_bounds(b)).hi
        checks["all_b"] = s-I(0,max(0,affine,log_cost))
    else:
        checks["monotonicity"] = 2*M*(a+D)-FACTOR*u*D
        checks["small_b"] = 8*C*M-FACTOR*u*log_bounds(u/a)
    return checks


def height_cover(start,end,early,refine):
    stack = [(Q("5.0749"),Q("5.63"),0)]
    low = {}
    leaves = depth = 0
    while stack:
        pl,pr,plevel = stack.pop()
        p=box(pl,pr)
        zstack=[(start,end,0,refine)]
        local = []
        while zstack:
            left,right,level,inc = zstack.pop()
            result = height(left,right,p,early)
            good = result and all(v.lo>0 for v in result.values())
            if good and not inc:
                local.append((level,result))
                continue
            if not good and level>=7+plevel:
                require(plevel<10,f"unverified p={pl}..{pr},z={left}..{right}")
                mid=(pl+pr)/2
                stack.extend([(pl,mid,plevel+1),(mid,pr,plevel+1)])
                break
            inc -= int(bool(good))
            mid=(left+right)/2
            zstack.extend([(left,mid,level+1,inc),(mid,right,level+1,inc)])
        else:
            leaves += len(local)
            for level,ms in local:
                depth=max(depth,level+plevel)
                for key,value in ms.items():
                    low[key]=min(low.get(key,value.lo),value.lo)
    return leaves,depth,low


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--refine",type=int,choices=[0,1,2],default=0)
    r=ap.parse_args().refine
    require(G*FACTOR<1 and G>Q(4,5),"tail slope")
    require((1+C+Q(1,6)).hi < interval("1.86").lo, "stretch constant")
    require(Q("1.86")**2*CURVATURE+Q("2.72")*LIP<1,"supermodularity")
    require(69*SCALE<100*C.lo and 10*C.hi<7*SCALE, "log bounds")
    require(LIP/(2*CURVATURE)>1-START, "negative cost")
    require((2*C-1).lo>((1+C)*LIP).hi,"small beta")
    require((log_bounds(interval(Q(4,3)))+Q(1,18)).hi < interval(START).lo, "large beta")
    show("derivative",closed(Q(1,10),Q(3,4),derivative,r,"derivative"))
    show("endpoint",closed(Q(0),Q(128),endpoint,r,"endpoint"))
    show("z=2.4..4",height_cover(Q(12,5),Q(4),True,r))
    show("z=4..32",height_cover(Q(4),Q(32),False,r))
    print("PASS")


if __name__=="__main__":
    main()
