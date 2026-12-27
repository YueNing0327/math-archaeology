"""Exact rational intervals for the two scalar endpoint tests in entropy.md.
Run: python -B verify_entropy.py.  Requires only the Python standard library.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

P = F(443, 100)
K = F(301, 1000)
UNIT = 1 << 52
ZERO, ONE = F(0), F(1)


def log_series(x):
    """Lower bound for log x on [1,2]; error < 2^-57."""
    assert 1 <= x <= 2
    t = (x - 1) / (x + 1)
    z, value = t*t, ZERO
    for j in range(16, -1, -1):
        value = value*z + F(1, 2*j+1)
    return 2*t*value


assert 2 * F(1, 3)**35 / (35*(1-F(1,9))) < F(1, 1 << 57)
LOG_TWO = log_series(F(2))


@lru_cache(None)
def log_low(x):
    assert x > 0
    j = 0
    while x < 1:
        x *= 2
        j -= 1
    while x >= 2:
        x /= 2
        j += 1
    value = log_series(x) + j*LOG_TWO + min(0, j)*F(1, 1 << 57)
    return F((UNIT*value).__floor__(), UNIT)


def power_bounds(v,p):
    """Outward dyadic bounds for (1-v)**p."""
    assert 0 < v <= 1
    power = (1-v)**p.numerator
    right = power.numerator * UNIT**p.denominator // power.denominator
    lo, hi = 0, UNIT
    while lo+1 < hi:
        mid = (lo+hi)//2
        if mid**p.denominator <= right:
            lo = mid
        else:
            hi = mid
    return F(lo,UNIT), F(hi,UNIT)


@lru_cache(None)
def upper_kernel(v):
    """Upper bound for omega_P(v)/v, decreasing in v."""
    if v == 0:
        return P-1
    return (1-1/P)*(1-power_bounds(v,P)[0])/v


def low_lambda(x):
    return x if x <= K else K*(1+log_low(x/K))


def high_lambda(x):
    return x if x <= K else K*(1-log_low(K/x))


def low_average(v,s):
    """Lower bound for integral_s^1 lambda(v/t) dt / ((1-s)*v)."""
    if s == 1:
        return low_lambda(v)/v
    u = v/s
    if u <= K:
        return log_low(1/s)/(1-s)
    if v >= K:
        integral = K*(1-s)/v
    else:
        integral = log_low(K/v) + 1-K/u
    return ((low_lambda(v)-s*high_lambda(u))/v+integral)/(1-s)


def low_misalignment(m):
    return max(ZERO, m-high_lambda(m))


def bottom(v,s):
    """Minimum for b=0."""
    m = min(ONE, K+v/(1-s))
    return low_misalignment(m)/v + log_low(1/m)/(1-s)


def top(v,s):
    """Minimum for b=1-m, retaining s/v>=1."""
    q = max(s,v)/(1-s)
    result = low_misalignment(ONE)
    line = 2+K-q
    disc = line**2-8*K
    if line > 0 and disc > 0:
        root = isqrt((disc.numerator*UNIT**2)//disc.denominator)
        lower = (line-F(root+1,UNIT))/2
        upper = (line-F(root,UNIT))/2
        if lower <= 1 and upper >= K:
            lower,upper = max(K,lower),min(ONE,upper)
            result = min(result,low_misalignment(lower)+q*log_low(2-upper))
    return result/v


def verify():
    # dyadic boxes for v and s; boxes wholly above the diagonal can be dropped.
    todo = [(ZERO,ONE,ZERO,ONE,0)]
    count = discarded = depth = 0
    while todo:
        a,b,c,d,j = todo.pop()
        if a >= d:
            discarded += 1
            continue
        lower = low_average(b,d)
        if upper_kernel(a) <= lower + min(bottom(b,c),top(b,c)):
            count += 1
            depth = max(depth,j)
            continue
        assert j < 65, (a,b,c,d,j)
        if b-a >= d-c:
            mid = (a+b)/2
            todo.extend(((a,mid,c,d,j+1),(mid,b,c,d,j+1)))
        else:
            mid = (c+d)/2
            todo.extend(((a,b,c,mid,j+1),(a,b,mid,d,j+1)))
    return count,discarded,depth


def obstruction():
    """Verify the integral obstruction using a single rational contact width."""
    v,p = F(161,1000),F(1183,250)
    lhs = (1-v)/v*(1-1/p)*(1-power_bounds(v,p)[1])
    rhs = -log_low(v) + (-log_low(1/(2-v))-v*log_low((2-v)/v)/2)/(1-v)
    assert lhs-rhs > F(1,5000)
    return p,v,(lhs-rhs)*1000000//1


def samples():
    """Floating smoke test only: independent primitive, including nonconstant m."""
    from math import log
    from random import Random
    rng = Random(816)
    p,k = float(P),float(K)

    def omega(x):
        return (1-1/p)*(1-(1-x)**p)

    def chi(x):
        return 0 if x < k else x-k*(1+log(x/k))

    def integral(v,left,right):
        cut = min(right,max(left,v/k))
        def primitive(t):
            return k*t*(2+log(v/(k*t))) if v else 0
        return primitive(cut)-primitive(left)+v*log(right/cut)

    for _ in range(250000):
        s = rng.random()
        v,d,m = s*rng.random(),1-s,rng.random()
        b = rng.random()*(1-m)
        claim = d*omega(v)-integral(v,s,1)
        assert claim <= min(-v*log(m),s*log(2-m),s*log(1+b)-v*log(b+m))+d*chi(m)

    checked = 0
    for _ in range(25000):
        n = rng.randrange(2,30)
        steps = [rng.random()**3 for _ in range(n)]
        total = sum(steps)
        steps = [x/total for x in steps]
        occupied = [rng.randrange(2) for _ in steps]
        b = rng.random()
        levels = sorted(((1-b)*rng.random() for _ in steps),reverse=True)
        v = s = sum(x*t for x,t in zip(steps,occupied))
        if not s:
            continue
        claim = w = 0
        budget = s*log(1+b)
        for dt,t,m in zip(steps,occupied,levels):
            if t:
                v = max(0,v-dt)
                budget -= dt*log(b+m)
            else:
                claim += dt*omega(v)-integral(v,s+w,s+w+dt)
                w += dt
                budget += dt*chi(m)
        assert claim <= budget+1e-12
        checked += 1
    return 250000,checked


if __name__ == "__main__":
    import sys
    print(P,K,verify())
    print(obstruction())
    if "--sample" in sys.argv:
        print("floating only:",samples())
