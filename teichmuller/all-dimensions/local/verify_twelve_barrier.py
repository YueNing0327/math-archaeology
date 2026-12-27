"""Rational obstructions to arbitrary-label supermodularity at n=12."""
from fractions import Fraction as Q

from verify_lower import C, SCALE, interval, log_bounds, power, require
from ramp_constants import I, exp_point


P = interval("5.94615")
D0 = Q(".16")
L0 = Q("1.853")
K0 = 2*L0 - 1


def exponential(x):
    return I(exp_point(x.lo).lo, exp_point(x.hi).hi)


def loss(v):
    return (1-1/P)*(1-v)*(1-power(1-v, P))/v


def main():
    require((1+C+D0).lo > interval(L0).hi, "minimal length constant")
    v = interval(".29")
    t = -log_bounds(v)+D0*(1-v)/v
    gap1 = loss(v)-10*(exponential(t/10)-1)
    v = interval(".1133")
    u = log_bounds(2/v)
    s = interval("2.86")
    require(u.lo > s.hi and (D0*(1-v)/v).lo > C.hi, "terminal branch")
    q = (1-exponential(-K0*u/(L0**2)))/K0
    gap2 = loss(v)-10*(exponential(s/10)-1)-(u-s)*(1+q)
    for key, value in (("small d",gap1), ("large d",gap2), ("slope",q)):
        print(key, "bounds x 10^-12", value.lo*10**12//SCALE,
              -((-value.hi*10**12)//SCALE))
    require(gap1.lo > 0 and gap2.lo > 0, "obstruction")
    print("PASS: price-class obstruction, NOT a shape counterexample")


if __name__ == "__main__":
    main()
