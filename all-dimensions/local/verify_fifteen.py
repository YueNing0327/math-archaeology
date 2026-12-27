"""Outward interval checks for the change of scale in fifteen.md."""
import argparse
from fractions import Fraction as Q

from verify_lower import box, closed, show
from ramp_constants import C, I, SCALE, interval, log_bounds, power, require


P = box("5.67", "5.73")
GAMMA = 1 - 1/P
ALPHA, ETA = Q(".43"), Q(".92")
SLOPE, CURVATURE, START = Q(".249"), Q(".093"), Q(".12")
FACTOR = 1 + SLOPE
STRETCH = 12*C
ROW = ETA*STRETCH
ROW_POWER = power(ROW, P)


def derivative(left, right):
    # The reserve is decreasing in beta, and the charge is nonincreasing.
    low, high = interval(left), interval(right)
    xi = min(C.hi, ((1-low)/(6*low)).hi)
    extra = I(xi, xi)
    t = -log_bounds(low) + extra
    slope = min(interval(SLOPE).hi, max(0, (CURVATURE*(t-START)).hi))
    return {"reserve": high-1-log_bounds(high)-(1+extra)*I(slope, slope)}


def slab(left, right):
    # x = (ROW/z)^p.  Only an upper bound for 1/z is used.
    x = box(left, right)
    inv_z = power(x, 1/P)/ROW
    top = min(interval(Q(5, 12)).hi, inv_z.hi)
    inv_z = I(top, top)
    t = x/ROW_POWER
    X = power(1+t, GAMMA)
    Y = X/power(1+x, GAMMA)
    R = power(1+1/x, -GAMMA)
    h = (X*inv_z-t)/GAMMA
    h2 = ALPHA*STRETCH*(1-R)*X*inv_z/GAMMA
    a = (1-FACTOR*h).low()
    N = (1-Q(9,8)*FACTOR*h-Q(".78")*h2).low()
    D = ((1-ALPHA)*X+ALPHA*Y).low()
    s = ALPHA*x*Y/ETA-t
    if min(a.lo, N.lo, D.lo) <= 0:
        return None
    u = 1+a
    w = FACTOR*u
    if (w-2*N).lo <= 0:
        return None

    def cost(b):
        return w*log_bounds(u/(a+D*b))
    affine = max((cost(0)-STRETCH*N).hi, cost(1).hi)
    stationary = 2*N*a/((w-2*N)*D)
    b = I(min(SCALE, stationary.lo), min(SCALE, stationary.hi))
    log_cost = (cost(b)+2*N*log_bounds(b)).hi
    return {"a": a, "N": N, "D": D, "gap": s-I(0, max(0, affine, log_cost))}


def tail():
    require((ROW-interval("7.5")).lo > 0 and (ROW-interval("7.73")).hi < 0,
            "scaled row")
    require(Q("7.5")**6/16**6 > Q(1,128) and (Q("7.73")/Q("2.4"))**6 < 2048,
            "finite x range")
    require((Q("7.73")/16)**5 < Q(1,32) and 16**5 > 10**6, "tail x and t")
    require((GAMMA-Q(".82")).lo > 0 and (GAMMA-Q(".826")).hi < 0, "gamma")
    require(STRETCH.hi < interval("8.4").lo and STRETCH.lo > 8*SCALE, "stretch")
    X, Y = Q("1.001"), Q(".969")
    require(Q(32,33) > Y and 1-ALPHA+ALPHA*Y > Q(".98"), "projection")
    h = X/(16*Q(".82"))
    h2 = ALPHA*Q("8.4")*h
    a, N = Q(".90"), Q(".67")
    require(1-FACTOR*h > a and 1-Q(9,8)*FACTOR*h-Q(".78")*h2 > N, "tail entropy")
    require(2*N*(a+Q(".98")) > 2*FACTOR*X, "log branch")
    require(8*N > 2*FACTOR*(2/a-1), "affine branch")
    require(1-ETA/(ALPHA*Q("7.5")**5*Y) > Q(".999"), "s")
    require(ALPHA*Q(".826")/(32*(1+a)) < Q(".01"), "k/u")
    require(FACTOR*ETA*Q(".826") < Q(".999")*Q(".99"), "tail endpoint")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=[0, 1, 2], default=0)
    refine = parser.parse_args().refine
    require(START+SLOPE/(2*CURVATURE) > 1, "large negative argument")
    require((3*C-1).lo > ((1+C)*SLOPE).hi, "small beta")
    require((log_bounds(interval(Q(20,19)))+Q(1,114)).hi < interval(START).lo,
            "large beta")
    show("derivative", closed(Q(1,10), Q(19,20), derivative, refine, "derivative"))
    tail()
    show("z=2.4..16", closed(Q(1,128), Q(2048), slab, refine, "height"))
    print("PASS: derivative, scaled row, high-z budget and tail constants")


if __name__ == "__main__":
    main()
