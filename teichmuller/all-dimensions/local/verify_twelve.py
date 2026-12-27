"""Outward interval checks for the change of scale in twelve.md."""
import argparse
from fractions import Fraction as Q

from verify_lower import box, closed, show
from ramp_constants import C, I, SCALE, interval, log_bounds, power, require


P = box("5.94", "6")
GAMMA = 1 - 1/P
ALPHA, ETA = Q(".57"), Q(".87")
FACTOR = Q("1.334")
STRETCH = 12*C
ROW = ETA*STRETCH


def correction():
    M, d, cap = Q(".334"), Q(1,6), Q(".694")
    require(1+M == FACTOR and 1+d+cap < Q("1.861"), "constants")
    require(interval(".693").hi < C.lo and C.hi < interval(cap).lo, "c")
    K = (1-Q("1.25")*M)/Q("5.8")
    require(Q(".347")*(cap+d) < M, "inside decreases to right endpoint")
    require(Q("1.25")*Q("1.861")**2 < Q("5.8"), "slope endpoint")
    previous = mass = Q(0)
    for end, fee in ((".44", "0"), (".50", ".132"), (".56", ".226"),
                     (".63", ".30"), (".694", ".347")):
        v, phi = Q(end), Q(fee)
        y = d+v
        require(K*(1+y)**2+(1+2*y)*M < 1+phi*y**2, "inside")
        mass += (v-previous)*phi
        previous = v
    require((M+K)*Q("1.861")+Q(".347")*(cap+d)**2/4 < Q(".874"),
            "at least one outside")
    cost = 12*cap*(cap+d)*mass
    require(cost < Q(".464"), "surcharge")
    require(Q(8,3)*d < Q(1,2) and 1-2*d == Q(2,3), "joint entropy")
    print("exact: marginal mass", mass, "compression loss / V2 <=", cost, "< .464")


def envelope(a, D, N, upper, factor, overlap):
    # b in (0, upper]. Both components of C_b must be accounted for.
    u = 1+a
    w = factor*u
    require((w-2*N).lo > 0, "stationary denominator")

    def cost(b):
        return w*log_bounds(u/(a+D*b))
    affine = max((cost(0)-overlap*N).hi, (cost(upper)-overlap*N*(1-upper)).hi)
    stationary = 2*N*a/((w-2*N)*D)
    b = I(min(interval(upper).hi, stationary.lo), min(interval(upper).hi, stationary.hi))
    log_cost = (cost(b)+2*N*log_bounds(b)).hi
    return max(0, affine, log_cost)


def slab(left, right, *, exponent=P, factor=FACTOR, eta=ETA, alpha=ALPHA,
         payment=STRETCH, entropy=Q(".78"), start=Q(2), overlap=STRETCH,
         retained=Q(2,3)):
    # The endpoint payment and the original overlap are distinct.
    gamma = 1-1/exponent
    row = eta*payment
    # x = (row/z)^p. Only an upper bound for 1/z is used.
    x = box(left, right)
    inv_z = power(x, 1/exponent)/row
    top = min(interval(1/start).hi, inv_z.hi)
    inv_z = I(top, top)
    t = x/power(row, exponent)
    X = power(1+t, gamma)
    Y = X/power(1+x, gamma)
    R = power(1+1/x, -gamma)
    h = (X*inv_z-t)/gamma
    h2 = alpha*payment*(1-R)*X*inv_z/gamma
    a = (1-factor*h).low()
    L = (1-Q(9,8)*factor*h).low()
    N = (L-entropy*h2).low()
    D = ((1-alpha)*X+alpha*Y).low()
    # x/(1+x)^gamma is increasing for each gamma.
    s = alpha*x.low()*X/(eta*power(1+x.low(), gamma))-t
    if min(a.lo, N.lo, D.lo) <= 0:
        return None
    if retained is None:
        # Adaptive overlap: min(L*C_b, N*A0) for every b, including the small end.
        capped = factor*(1+a)*log_bounds((1+a)/a)-overlap*N
        gap = s-I(0, max(capped.hi, envelope(a,D,L,1,factor,overlap)))
        return {"a": a, "N": N, "D": D, "gap": gap}
    joint = retained*L-entropy*h2
    gap = s-I(0, max(envelope(a, D, N, Q(1,4), factor, overlap),
                     envelope(a, D, L, 1, factor, overlap)))
    return {"a": a, "N": N, "D": D, "joint": joint, "gap": gap}


def tail():
    require((ROW-interval("7.2")).lo > 0 and (ROW-interval("7.4")).hi < 0,
            "scaled row")
    require(Q("7.2")**6/32**6 > Q(1,16384) and (Q("7.4")/2)**6 < 4096,
            "finite x range")
    require((Q("7.4")/32)**5 < Q(1,32) and 32**5 > 10**6, "tail x and t")
    require((GAMMA-Q(".82")).lo > 0 and (GAMMA-Q(".834")).hi < 0, "gamma")
    require(STRETCH.hi < interval("8.4").lo and STRETCH.lo > 8*SCALE, "stretch")
    X, Y = Q("1.001"), Q(".969")
    require(Q(32,33) > Y and 1-ALPHA+ALPHA*Y > Q(".98"), "projection")
    h = X/(32*Q(".82"))
    h2 = ALPHA*Q("8.4")*h
    a, N = Q(".94"), Q(".79")
    require(1-FACTOR*h > a and 1-Q(9,8)*FACTOR*h-Q(".78")*h2 > N, "tail entropy")
    require(2*N*(a+Q(".98")) > 2*FACTOR*X, "log branch")
    require(8*N > 2*FACTOR*(2/a-1), "affine branch")
    require(1-ETA/(ALPHA*Q("7.2")**5*Y) > Q(".999"), "s")
    require(ALPHA*Q(".834")/(32*(1+a)) < Q(".01"), "k/u")
    require(FACTOR*ETA*Q(".834") < Q(".999")*Q(".99"), "tail endpoint")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=[0, 1, 2], default=0)
    refine = parser.parse_args().refine
    correction()
    tail()
    results = [closed(Q(2)**j, Q(2)**(j+1), slab, refine, "height")
               for j in range(-14, 12)]
    low = {key: min(row[2][key] for row in results) for key in results[0][2]}
    show("z=2..32", (sum(row[0] for row in results),
                          max(row[1] for row in results), low))
    print("PASS: scaled row, high-z budget and tail constants")


if __name__ == "__main__":
    main()
