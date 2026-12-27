"""Exact bounds for rank-first.md. Standard library only; no floating point."""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, isqrt

P = Q(9411, 1000)
G = 1-1/P
G_UP = Q(447, 500)
LOW, MID, HIGH = Q(7, 25), Q(4, 9), G_UP
UNIT = 10**9


def require(test, detail):
    if not test:
        raise ArithmeticError(detail)


def up(q, scale=UNIT):
    return Q(-((-q*scale)//1), scale)


def down(q, scale=UNIT):
    return Q((q*scale)//1, scale)


def omega_bounds(t):
    # 1-(1-t)^rho = sum c_i t^i; replace the tail by 0 or sum(tail)*t^6.
    rho = P-9
    c = rho
    poly, total = Q(0), Q(0)
    for k in range(1, 6):
        poly += c*t**k
        total += c
        c = c*(k-rho)/(k+1)
    u = (1-t)**9
    return G*(1-u+u*poly), G*(1-u+u*(poly+(1-total)*t**6))


@lru_cache(None)
def omega_up(t):
    return up(omega_bounds(t)[1])


@lru_cache(None)
def integral(z):
    """Enclose H(1/z-1) with rational endpoints."""
    w = (1-z)/(1+z)
    log_lower = 2*sum(w**(2*j+1)/(2*j+1) for j in range(16))
    error = 2*w**33/(33*(1-w*w))
    lower = log_lower + sum((1-z**j)/j for j in range(1, 9))
    rho = P-9
    c, total = rho, Q(0)
    for k in range(1, 7):
        moment = sum((-1)**j*comb(k-1, j)*(1-z**(9+j))/(9+j) for j in range(k))
        if k == 6:
            error += (1-total)*moment
        else:
            lower += c*moment
        total += c
        c = c*(k-rho)/(k+1)
    return down(G*lower), up(G*(lower+error))


def tangent(t):
    z = 1/(1+t)
    lo, hi = omega_bounds(1-z)
    return up(hi/t, 100000), down(2-integral(z)[1]+lo, 100000)


TANGENTS = [tangent(Q(x, 20)) for x in (2, 4, 8, 10, 12, 15, 20, 22, 25, 28, 30, 32)]
require(all(a>0 and b>0 for a,b in TANGENTS), "tangent signs")


def phi_up(L):
    # Only L>=7/25 is used.
    return 3-Q(isqrt((4*UNIT**2)//L), UNIT)


def good_value(r):
    # Upper bound on max_{z >= r} (z-r) [H((1-z)/z)-1].
    z = Q(454, 1000)+Q(54, 100)*r-Q(15, 100)*r*r
    require(r <= z < 1, "good-row test point")
    lo, hi = integral(z)
    w0, w1 = omega_bounds(1-z)
    d0 = lo-1 - (z-r)*w1/(z*(1-z))
    d1 = hi-1 - (z-r)*w0/(z*(1-z))
    return up(max(0, (z-r)*(hi-1)+max(d0*d0, d1*d1)/(2*G)))


GOODS = [good_value(Q(i, 96)) for i in range(45)]


def good_bound(r):
    k = (96*r)//1
    u = 96*r-k
    return (1-u)*GOODS[k]+u*GOODS[k+1]


def bad_gain(f, y):
    return min(a*f-b*y for a, b in TANGENTS)


def check_small():
    for t, slope, drop in ((Q(3,5), Q(148,100), Q(86,100)),
                           (Q(1), Q(9,10), Q(41,100)),
                           (Q(8,5), Q(56,100), Q(0))):
        a,b = tangent(t)
        require(a <= slope and b >= drop, ("tangent", t, a,b))
    require(Q(148,86)<Q(7,4), "small-f height")
    require(G*Q(4,13)<Q(41,100), "small-f increment")
    require(Q(13,24)*5*Q(5,6)**5 >= Q(9,10), "p=6")
    require((Q(13,24)*(P-1))**2 * Q(5,6)**17 >= Q(9,10)**2, "p=P")
    require((5+5)**4*Q(1,10) <= 1024, "h6 at most 5")
    h6=Q(5,6)*9*(1-Q(9,10)**6)
    require((h6+5)**4*Q(1,6) <= 1024, "h6 past 1/10")
    require((Q(64,100)+5*Q(1,6))**4<=1024*Q(1,6)**3, "budget at 1/6")
    require(Q(3,4) > Q(71,100), "budget at 1/4")
    require(G_UP*Q(44,100)+Q(56,100)**2 < Q(71,100), "large f")
    require(GOODS[0]<Q(3,4) and phi_up(LOW) < -Q(3,4), "short good rows")
    print("PASS: small f, large f, good rows and integral tangents",flush=True)


def bad_boxes(F0,F1,cap):
    todo = [(F0,F1,Q(0),Q(1),Q(0),F1,0)]
    count=depth=0
    while todo:
        f,F,y,Y,v,V,d=todo.pop()
        if v>F or y>1-f:
            continue
        f=max(f,v)
        F=min(F,1-y)
        Y=min(Y,1-f)
        V=min(F,V)
        if f>F:continue
        # K=y omega(f)+(1-f-y)omega(v), increasing in y for fixed (f,v).
        k=Y*omega_up(F)+(1-f-Y)*omega_up(V)
        extra=bad_gain(F,y)
        if V+Y<1:
            h=V/(2-2*Y-V)
            log=2*(h+h**3/3+h**5/5+h**7/7+h**9/(9*(1-h*h)))
            extra=min(extra,bad_gain(F-v,y)+Y*G*log)
        if k+max(0,extra)<=cap:
            count+=1
            depth=max(depth,d)
            continue
        require(d<45, ("bad unresolved",f,F,y,Y,v,V,k,extra))
        a=[f,F,y,Y,v,V,d+1]
        spans=(F-f,Y-y,V-v)
        i=2*spans.index(max(spans))
        b=a.copy()
        a[i+1]=b[i]=(a[i]+a[i+1])/2
        todo.extend([tuple(a),tuple(b)])
    print(f"PASS: bad rows {F0}..{F1}, {count} cells, depth {depth}",flush=True)


def check_top_case(F0,F1,cap):
    todo=[(F0,F1,0)]
    count=0
    while todo:
        f,F,d=todo.pop()
        if (1-f)*omega_up(F)+max(0,bad_gain(F,1-F))<=cap:
            count+=1
            continue
        require(d<25,("upper bad unresolved",f,F))
        a=(f+F)/2
        todo.extend([(f,a,d+1),(a,F,d+1)])
    print(f"PASS: top rows {F0}..{F1}, {count} cells", flush=True)


@lru_cache(None)
def bad_excess(phi, c):
    # Sup (1-f)*(Gamma*(1-(1-f)^(113/12))+c-phi).
    a = G_UP+c-phi
    require(0 < a <= G_UP*Q(125, 12), "stationary point")
    target = (12*a/(125*G_UP))**12
    lo, hi = 0, 10**6
    while lo+1 < hi:
        mid=(lo+hi)//2
        if Q(mid,10**6)**113 < target:
            lo=mid
        else:
            hi=mid
    require(Q(hi,10**6)**113 >= target, "power enclosure")
    return a*Q(113,125)*Q(hi,10**6)


def check_moderate():
    require(P<=Q(113,12) and G < G_UP, "power and coefficient")
    require(phi_up(LOW)-Q(1,UNIT) >= -Q(4,5), "range of phi")
    require(bad_excess(Q(0),0) <= Q(631,1000), "bad zero")
    require(-Q(4,5)+bad_excess(-Q(4,5),0) <= Q(55,100), "bad tilted")
    require(Q(64,100)+Q(4,5)*Q(1,30) <= Q(71,100), "bad middle")
    todo = [(LOW, MID, 0)]
    count=depth=0
    n=64
    while todo:
        lo,hi,d = todo.pop()
        phi=phi_up(hi)
        B=Q(71,100)+phi/5
        k=1+max(0,B-Q(631,1000))
        good=[];bad=[]
        for j in range(n+1):
            r=lo*j/n
            good.append(-((-max(Q(0),phi+good_bound(r))*UNIT)//1))
            bad.append(-((-(B-k*r)*UNIT)//1))
        # A one-dimensional convex function of price t. Only success at the
        # selected price matters: the discrete minimization is not a premise.
        def bound(j):
            t=Q(j,1000)
            price=j*(UNIT//1000)
            vals=[max(a,b-price) for a,b in zip(good,bad)]
            return Q(2*sum(vals)-vals[0]-vals[-1],2*n*UNIT)+t*t/(2*lo)
        left,right=0,500
        while left < right:
            j=(left+right)//2
            if bound(j)<=bound(j+1):
                right=j
            else:
                left=j+1
        cost=bound(left)
        if cost<=lo:
            count+=1
            depth=max(depth,d)
        else:
            require(d<22,("moderate unproved",lo,hi,cost,left))
            mid=(lo+hi)/2
            todo.extend([(lo,mid,d+1),(mid,hi,d+1)])
    print(f"PASS: moderate L, {count} cells, depth {depth}",flush=True)


CUTS = (Q(46,100), Q(55,100), Q(65,100), Q(75,100), Q(85,100), G_UP)


@lru_cache(None)
def rebate(g):
    value=0
    for u,v in zip(CUTS,CUTS[1:]):
        m=max(Q(1,8),g)
        value+=(v-u)*(G_UP-(u+v)/2)*max(Q(0),1-m/u)**10
    return value


def check_long():
    for u in CUTS[:-1]:
        require(10*(G_UP-u)/u*(1-Q(1,8)/u)**9<=1, "rebate slope")
    todo=[(MID,CUTS[0],0,0),(CUTS[0],Q(1,2),0,0),
          (Q(1,2),Q(3,4),Q(1,10),0),(Q(3,4),G_UP,Q(9,50),0)]
    count=depth=needs=0
    while todo:
        lo,hi,c,d=todo.pop()
        require(phi_up(lo)-Q(1,UNIT)>=c or (lo==MID and not c), "good slope")
        J=bad_excess(phi_up(lo)-Q(1,UNIT),c)
        margin=lo*lo-hi*phi_up(hi)-(G_UP-lo)**2/2
        if margin >= J*J/4:
            count+=1
            depth=max(depth,d)
            continue
        if hi<=CUTS[0] and hi-lo<=Q(1,200):
            ok=True
            for i in range(64):
                a,b=CUTS[0]*i/64,CUTS[0]*(i+1)/64
                m=min(b,max(a,J/2))
                if margin + rebate(hi-a) < m*(J-m):
                    ok=False
                    break
            if ok:
                count+=1
                depth=max(depth,d)
                needs+=1
                continue
        require(d<22,("long unproved",lo,hi,margin-J*J/4))
        mid=(lo+hi)/2
        todo.extend([(lo,mid,c,d+1),(mid,hi,c,d+1)])
    print(f"PASS: long L, {count} cells ({needs} with rebate), depth {depth}",flush=True)


if __name__ == "__main__":
    check_small()
    for data in ((Q(1,6),Q(1,4),Q(64,100)),(Q(1,4),Q(56,100),Q(71,100))):
        check_top_case(*data)
        bad_boxes(*data)
    check_moderate()
    check_long()
