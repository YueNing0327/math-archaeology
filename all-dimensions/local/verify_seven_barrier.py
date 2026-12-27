"""Uniform obstruction to the separated large-height test in dimension seven."""
from fractions import Fraction as Q

from verify_lower import box
from verify_twelve_barrier import exponential
from ramp_constants import C, SCALE, interval, log_bounds, power, require


P = box("7.14", "7.141")
D_MIN = Q(".159")
F_MIN = Q("1.76")


def loss(v):
    # h_p(v) is nondecreasing in p.
    p = P.low()
    return (1-1/p)*(1-v)*(1-power(1-v, p))/v


def main():
    v = interval(".282")
    t = -log_bounds(v)+D_MIN*(1-v)/v
    d_gap = loss(v)-5*(exponential(t/5)-1)
    v = interval(".1136")
    u = log_bounds(2/v)
    log_f = log_bounds(interval(F_MIN))
    require((u-5*log_f).lo > 0, "tangent range")
    f_gap = loss(v)-F_MIN*u+5*(F_MIN*log_f-F_MIN+1)
    a0 = 2*C/D_MIN
    cap = power(power(a0+2, P)+power(a0, P)-1, 1/P)
    z, b = interval(10), Q(4,5)
    g = 1-1/P
    tau = power(z, -P)
    X = power(1+tau, g)
    h = (X/z-tau)/g
    a = 1-F_MIN*h
    U = 1+a
    denom = a+b*X
    require((1-b*X).lo > 0 and a.lo > 0, "domain")
    G = F_MIN*U*log_bounds(U/denom)+2*a*log_bounds(interval(b))
    B = F_MIN*U*b*X/denom
    price = X*cap/z
    obstruction = G-price/P*power(price/B,P-1)
    for name, margin in (("d",d_gap),("F",f_gap),("height",obstruction)):
        print(name, "gap lower bound in units of 1e-12:", margin.lo*10**12//SCALE)
        require(margin.lo > 0, name)
    print("PASS: relaxation fails, not a geometric counterexample.")


if __name__ == "__main__":
    main()
