"""Directed pressure certificate for ring-slit.md; Python 3.11+.

Run python -B verify_ring_slit.py with verify_winding.py and verify_ring.py.
The finite grid certifies a uniform real interval, not a random sample.
"""
from fractions import Fraction as Q
from math import isqrt

from verify_ring import chord
from verify_winding import PI, Interval, log_bounds, require, show


def check_slit():
    ratio = Q(14, 25)
    rho = 4*ratio/(1+ratio)**2
    c = -log_bounds(rho)
    center = -log_bounds(ratio)/2-c*(1+4*ratio/3+ratio**2/3)/2
    require(0 < c.lo <= c.hi < Q(84, 1000), "slit normalization")
    require(Q(213, 1000) < center.lo <= center.hi < Q(214, 1000), "tip pressure")
    end = Q(561, 1000)
    require(4*end/(1+end)**2*(1-PI.hi**2/40000) > rho, "central band")
    require(1/(2*ratio)+c.hi*(4+2*end)/6 < 1, "pressure derivative")
    require(4*c.hi/3 < 2*log_bounds(Q(4, 3)).lo, "even-offset saving")
    minimum = log_bounds(PI.hi**2/8).hi
    sqrt3_low = Q(isqrt(3*10**40), 10**20)
    maximum = log_bounds(Q(2)/(3-sqrt3_low)**2).lo
    require(minimum < Q(212, 1000) and Q(215, 1000) < maximum,
            "original twelve-cell template")
    require(4*c.hi*PI.hi**4/300 < Q(8, 25)*Q(83, 100)**2,
            "small beta range")
    mesh = 2000
    terms = 100
    unit = 10**15

    def sine(j):
        # sin(2*pi*j/mesh), all sampled phases are in [0,1/2].
        require(0 <= j <= mesh//2, "sine quadrant")
        n = min(2*j, mesh-2*j)
        return chord(mesh, n)/2 if n else Interval(Q(0), Q(0))

    def cosine(j):
        if j <= mesh//4:
            return sine(mesh//4-j)
        return -sine(j-mesh//4)

    def slope(j):
        s, t = sine(j), cosine(j)
        return c*s*(-4+2*t)/(6*PI)+Q(j, mesh)

    smallest = None
    for j in range(mesh//10, mesh//2):
        low = slope(j).lo
        require(0 < low < Q(1, 2), "positive half-slope")
        upper = c.hi*(1-cosine(j+1).lo)**2/3
        total = 0
        for n in range(1, terms+1):
            pos = (n*low.denominator)//low.numerator
            total += (2*unit)//(2*pos+1)**2
        gap = Q(total, unit)-upper
        require(gap > Q(2146, 10**6), (j, mesh, "mechanical compensation"))
        smallest = min(smallest, gap) if smallest is not None else gap
    print("Slit center:", show(center, 12), "grid gap >",
          (smallest*10**6)//1, "* 10^-6")


if __name__ == "__main__":
    check_slit()
