"""Outward interval checks for the change of scale in thirteen.md."""
import argparse
from fractions import Fraction as Q

from verify_lower import box, closed, show
from ramp_constants import C, I, SCALE, interval, log_bounds, power, require


P = box("5.78", "5.87")
GAMMA = 1 - 1/P
ALPHA, ETA = Q(".47"), Q(".91")
FACTOR = Q("1.301")
STRETCH = 2*C/Q(".173")
ROW = ETA*STRETCH
ROW_POWER = power(ROW, P)


def envelope(a, D, N, upper):
    # b in (0, upper]. Both components of C_b must be accounted for.
    u = 1+a
    w = FACTOR*u
    require((w-2*N).lo > 0, "stationary denominator")

    def cost(b):
        return w*log_bounds(u/(a+D*b))
    affine = max((cost(0)-STRETCH*N).hi, (cost(upper)-STRETCH*N*(1-upper)).hi)
    stationary = 2*N*a/((w-2*N)*D)
    b = I(min(interval(upper).hi, stationary.lo), min(interval(upper).hi, stationary.hi))
    log_cost = (cost(b)+2*N*log_bounds(b)).hi
    return max(0, affine, log_cost)


def slab(left, right):
    # x = (ROW/z)^p.  Only an upper bound for 1/z is used.
    x = box(left, right)
    inv_z = power(x, 1/P)/ROW
    top = min(interval(Q(20, 43)).hi, inv_z.hi)
    inv_z = I(top, top)
    t = x/ROW_POWER
    X = power(1+t, GAMMA)
    Y = X/power(1+x, GAMMA)
    R = power(1+1/x, -GAMMA)
    h = (X*inv_z-t)/GAMMA
    h2 = ALPHA*STRETCH*(1-R)*X*inv_z/GAMMA
    a = (1-FACTOR*h).low()
    L = (1-Q(9,8)*FACTOR*h).low()
    N = (L-Q(".78")*h2).low()
    D = ((1-ALPHA)*X+ALPHA*Y).low()
    # x/(1+x)^gamma is increasing for each gamma.
    s = ALPHA*x.low()*X/(ETA*power(1+x.low(), GAMMA))-t
    if min(a.lo, N.lo, D.lo) <= 0:
        return None
    joint = Q(4,5)*L-Q(".78")*h2
    gap = s-I(0, max(envelope(a, D, N, Q(1,2)), envelope(a, D, L, 1)))
    return {"a": a, "N": N, "D": D, "joint": joint, "gap": gap}


def tail():
    require((ROW-interval("7.2")).lo > 0 and (ROW-interval("7.4")).hi < 0,
            "scaled row")
    require(Q("7.2")**6/32**6 > Q(1,16384) and (Q("7.4")/Q("2.15"))**6 < 2048,
            "finite x range")
    require((Q("7.4")/32)**5 < Q(1,32) and 32**5 > 10**6, "tail x and t")
    require((GAMMA-Q(".82")).lo > 0 and (GAMMA-Q(".83")).hi < 0, "gamma")
    require(STRETCH.hi < interval("8.4").lo and STRETCH.lo > 8*SCALE, "stretch")
    X, Y = Q("1.001"), Q(".969")
    require(Q(32,33) > Y and 1-ALPHA+ALPHA*Y > Q(".98"), "projection")
    h = X/(32*Q(".82"))
    h2 = ALPHA*Q("8.4")*h
    a, N = Q(".94"), Q(".82")
    require(1-FACTOR*h > a and 1-Q(9,8)*FACTOR*h-Q(".78")*h2 > N, "tail entropy")
    require(2*N*(a+Q(".98")) > 2*FACTOR*X, "log branch")
    require(8*N > 2*FACTOR*(2/a-1), "affine branch")
    require(1-ETA/(ALPHA*Q("7.2")**5*Y) > Q(".999"), "s")
    require(ALPHA*Q(".83")/(32*(1+a)) < Q(".01"), "k/u")
    require(FACTOR*ETA*Q(".83") < Q(".999")*Q(".99"), "tail endpoint")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=[0, 1, 2], default=0)
    refine = parser.parse_args().refine
    tail()
    results = [closed(Q(2)**j, Q(2)**(j+1), slab, refine, "height")
               for j in range(-14, 11)]
    low = {key: min(row[2][key] for row in results) for key in results[0][2]}
    show("z=2.15..32", (sum(row[0] for row in results),
                          max(row[1] for row in results), low))
    print("PASS: scaled row, high-z budget and tail constants")


if __name__ == "__main__":
    main()
