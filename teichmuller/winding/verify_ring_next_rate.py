"""Exact arithmetic checks for ring-next-rate.md (Python 3.11+).

Run python -B verify_ring_next_rate.py in this directory.  No attempt is made
to enumerate the asymptotic regime, or to solve a boundary-value problem.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt

from verify_winding import LOG2, PI, log_bounds, require


DELTA = Q(1, 2**12)


def scale_bounds():
    d = DELTA
    p = PI.hi
    star = log_bounds(16/PI.lo).hi
    require(2*star + 2*(1+log_bounds(p).hi) < 8 and
            8/PI.lo+2 < 5, "continuous potential and height")
    require((p*p/6)/(1-p*p/(6*65**2)) < 2, "sine correction")
    require(8*p+4*(12*p*p+8) < 2**10, "low bands")
    # 2 sqrt(2)+4 < 7 and 2 sqrt(4+64) < 18
    require(4*2 < (7-4)**2 and 4*68 < 18**2, "high bands")
    require(1+Q(1)/(1-Q(71,100)) < 5 and Q(71,100)**2 > Q(1,2),
            "dyadic sum")
    require((2**10*5*5)**2 < 2**30 and
            30+2*16+4-930 == -864, "exceptional roots")
    # k^(-1/6), L/k, 1/L <= delta^12.  Use only this weaker budget.
    require(d**10 < Q(1,2**16), "local quadratic correction")
    require(Q(1,2**15)+d**10/2 < Q(1,2**14) and
            4*Q(1,2**14) == Q(1,64)**2, "peak radius")
    local_mean = Q(4*8**2*4, 2**15*2*3)
    require(local_mean < Q(1,128) and
            2*(Q(4*3,2**15)*d**12+Q(1,2**16))+local_mean < 1,
            "subtracting the mean, L/m <= 3 delta^12")
    require((1+80)*d**10 < Q(1,100) and
            2*((1+log_bounds(p).hi)/100+16*star*d**10) < Q(1,8),
            "triangular smearing")
    require(2*star+LOG2.hi+d**2/8 < 4, "inner target")
    require(930+8*12 == 1026 and
            31**4 * 2**930 < 2**(4*258) and
            log_bounds(4).hi**4 * 2**1026 < 2**(4*258),
            "global modulus")
    print("PASS: dyadic square sum, flatness, smearing and theorem constants.")


def record_bounds():
    d = DELTA
    require(d/2 > 0 and Q(1,16)+d*d/2 < Q(1,15), "peak slopes")
    require((d**(-2)+2)**2*d**12 < 4, "quadratic error at cutoff")
    require(2*d < Q(1,100) and Q(101,100*15) < Q(1,10),
            "rounding width and first resonance")
    require(2*Q(101,100) < 3 and
            8*2/Q("1.9")**2 < 5, "short-range loss")
    require(2+Q(2,15)+d*d/2 < 3 and 3+Q(8,4*2*3) < 4,
            "tail loss")
    require(8/(2*PI.hi)-d/100 >= 1 and
            Q(3,8)/(2*PI.lo)+d*d/100 <= Q(1,16) and
            1/(2*PI.lo)+(Q(1,100)+Q(1,2))*d/8 < Q(1,6),
            "angle to record parameters")
    require(Q(10,36)+(10+Q(1,8))/64 < Q(1,2) and 5*2**2+5+1 <= 31,
            "parabolic pinch")
    print("PASS: nearby even-integer collisions, tail and channel opening.")


def check_channel():
    d, radius = DELTA, Q(1,4)
    eighth = Q(1,8)
    tube = Q(1,32)
    # On the right outer arc u,v >= R/2; on the left middle ray
    # u=v=R/(2 sqrt(2)).  Enclose the latter between rationals.
    require(radius/2*(1-radius) >= Q(3,32) and
            radius/2*(1-2*radius) >= Q(1,16), "right arc")
    root = isqrt(2*10**40)
    lo = radius*10**20/(2*(root+1))
    hi = radius*10**20/(2*root)
    require(lo*(1-hi) > Q(1,16) and
            lo*(1-2*hi) > Q(1,16) and
            10*d+hi < eighth, "left exit point")
    require(8*d < Q(1,16)-tube and
            10*d+radius+tube < Q(3,8) and
            (10*d+radius+tube)**2/2 < Q(1,16) and
            (eighth+tube)**2/2 < tube, "horizontal clearance")
    require(1+101*d < Q("1.1") and
            Q("2.2")**2+1 < 3**2, "central path length")
    s = d*d/radius**2
    require(4*(1-s*s)*Q(1,2)/(1+s*s)**2 > 1 and
            1/(6*radius**2) > 1, "odd Poisson extension")
    require((4-Q(1,4))/radius**2 > 1, "quarter-annulus comparison")
    require(16*PI.hi+LOG2.hi < 52 and
            52+2*2*4/tube+6 < 580 and
            580+log_bounds(3).hi < 840*LOG2.lo and 840 < 864,
            "transfer versus excluded fraction")
    print("PASS: two bent sectors, Poisson lower bound and crossing cost.")


def finite_ring(signs):
    # The common additive constant in H drops out.  Work with k H and k Y.
    k = len(signs)
    heights = [0]
    for s in signs:
        heights.append(heights[-1]+k*s-1)
    require(heights.pop() == 0, "height closure")
    mean, rem = divmod(sum(heights), k)
    require(rem == 0, "odd k permits this integer scaling")
    heights = [x-mean for x in heights]
    primitive = [0]
    for j in range(1, k+1):
        primitive.append(primitive[-1]+heights[j % k])
    require(primitive.pop() == 0, "second primitive closure")
    for width in (1, 2, 3):
        weights = [(j, width-abs(j)) for j in range(1-width, width)]
        den = width**2
        h = [sum(w*heights[(i+j) % k] for j, w in weights)
             for i in range(k)]
        b = [sum(w*signs[(i+j) % k] for j, w in weights)
             for i in range(k)]
        # Phase at each cell start, measured in units 1/(k*den).
        phase = h[0]-den*heights[0]
        for i in range(k):
            require(h[(i+1) % k]-h[i] == k*b[i]-den, "smoothed increment")
            require((phase-h[i]+den*heights[i]) % (k*den) == 0,
                    "cell-start winding")
            phase += k*b[i]
            values = [
                den*(primitive[(i+n) % k]-primitive[i]+n*(n+1)//2)-n*h[i]
                for n in range(-k, k+1)]
            for n in range(1-k, k):
                idx = n+k
                second = values[idx-1]+values[idx+1]-2*values[idx]
                require(second == k*den*signs[(i+n) % k],
                        "corrected local primitive, including wrap")
        require(phase == h[0]-den*heights[0]+k*den, "one turn")


def resonance_grid():
    count = endpoints = triples = 0
    for denominator in range(16, 81):
        for numerator in range(1, denominator//16+1):
            for scale in (100, 101):
                # s=numerator/denominator, e=s*scale/100.
                base = 200*denominator
                margin = numerator*scale
                hits = {}
                for ell in range(2, 8*denominator//numerator+4):
                    center = 100*numerator*ell
                    upper = (center+margin)//base
                    lower = (-center+margin)//base
                    arm_sum = 2*(upper+lower)
                    collision = abs(center-base*upper) <= margin
                    require(arm_sum == (0 if collision else -2),
                            "reflected floor including negative arguments")
                    if collision:
                        n = upper
                        require(n >= 1 and 10*ell*numerator >= 19*n*denominator,
                                "positive resonance, minimum distance")
                        hits[n] = hits.get(n, 0)+1
                        endpoints += abs(center-base*n) == margin
                    count += 1
                require(max(hits.values()) <= 3, "at most three hits per band")
                triples += sum(n == 3 for n in hits.values())
    require(endpoints and triples, "test reaches endpoints and triple hits")
    print(f"PASS: {count} integer-arm pairs, including {endpoints} endpoint hits "
          f"and {triples} three-hit bands.")


def main():
    scale_bounds()
    record_bounds()
    check_channel()
    count = 0
    for k in range(3, 14, 2):
        for subset in combinations(range(k), k//2):
            finite_ring([-1 if i in subset else 1 for i in range(k)])
            count += 1
    print(f"PASS: {count} labeled rings, three triangular widths at all roots.")
    resonance_grid()


if __name__ == "__main__":
    main()
