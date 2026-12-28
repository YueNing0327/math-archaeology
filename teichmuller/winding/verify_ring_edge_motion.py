"""Rational checks of finite frozen-boundary equilibria, not the infinite limit."""
from fractions import Fraction as Q
from itertools import product

from verify_ring_airy import fundamental, slope
from verify_winding import Interval, PI, require, show

BRACKETS = (("2.33810741045", "2.33810741047"),
            ("4.08794944412", "4.08794944414"),
            ("5.52055982808", "5.52055982811"),
            ("6.78670809006", "6.78670809009"))
SLOPE = slope()
# Newton guesses in units of 10^-9. Only the rational tests below are trusted.
TRIALS = {
    Q(1, 2): [[1999264555], [1931577377, 3942367483],
              [1899220554, 3894969516, 5424575453]],
    Q(1): [[1700482038], [1560417799, 3804941145],
           [1493545494, 3705928798, 5335286735]],
    Q(2): [[1175489061], [889640658, 3551644721],
           [750743651, 3346505800, 5170069512]],
}


def divide(a, b):
    if b.hi < 0:
        return (-a)/(-b)
    return a/b


def near_roots():
    roots = []
    last = Q(0)
    for index, (a, b) in enumerate(BRACKETS):
        t, u = Q(a), Q(b)
        require(last < t < u and (u-last)**2*u < 4*PI.lo**2, "root count")
        for z, sign in ((t, (-1)**index), (u, -1*(-1)**index)):
            y = fundamental(-z, 0)+SLOPE*fundamental(-z, 1)
            require((sign*y).lo > 0, "root sign")
        roots.append(Interval(t, u))
        last = u
    require(roots[0].lo**3 > PI.hi**2, "first spacing bound")
    require(roots[1].hi**4 < 36*PI.lo**2*roots[0].lo, "first barrier term")
    return roots


def field(v, i, eta, roots):
    t = v[i]
    value = fundamental(-t, 0)+SLOPE*fundamental(-t, 1)
    deriv = -fundamental(-t, 0, True)-SLOPE*fundamental(-t, 1, True)
    r = divide(deriv, value)
    m = len(v)
    for a in roots[:m]:
        r = r-divide(Interval(Q(1), Q(1)), Interval(t, t)-a)
    for j, z in enumerate(v):
        if j != i:
            r += (1+eta*(abs(i-j) == 1))/(t-z)
    if i == m-1:
        r += divide(Interval(eta, eta), Interval(t, t)-roots[m])
    return r


def boxes():
    roots = near_roots()
    for eta, trials in TRIALS.items():
        prev = [r.lo for r in roots]
        for m, trial in enumerate(trials, 1):
            v = [Q(x, 10**9) for x in trial]
            margin = Q(1, 10**6)
            lo = [t-margin for t in v]
            hi = [t+margin for t in v]
            require(0 < lo[0] and hi[-1] < roots[m].lo, "trial range")
            require(all(a < b for a, b in zip(hi, lo[1:])), "disjoint")
            require(all(a < b for a, b in zip(hi, prev)), "decreasing m")
            for i in range(m):
                require(field(lo, i, eta, roots).lo > 0, "lower certificate")
                require(field(hi, i, eta, roots).hi < 0, "upper certificate")
            prev = lo
            print("eta", eta, "m", m, "V1", show(Interval(lo[0], hi[0]), 7))


def symmetric_flow():
    tests = 0
    for n in range(4, 13):
        m = n//2
        for left in product((1, 2, 3), repeat=m):
            if any(a < b for a, b in zip(left, left[1:])):
                continue
            gaps = left+left[:n-1-m][::-1]
            x = [Q(0)]
            for d in gaps:
                x.append(x[-1]+d)
            for eta in TRIALS:
                velocity = [-n*t+sum((1+eta*(abs(i-j) == 1))/(t-s)
                                     for j, s in enumerate(x) if j != i)
                            for i, t in enumerate(x)]
                for k in range(1, m):
                    if gaps[k-1] == gaps[k]:
                        require(2*velocity[k] > velocity[k-1]+velocity[k+1],
                                "not pointing inwards")
                        tests += 1
    print("PASS:", tests, "symmetric equal-gap faces and 9 frozen-tail boxes")


if __name__ == "__main__":
    boxes()
    symmetric_flow()
