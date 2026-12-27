"""Directed rational certificates for seven-next-small.md (infinite row scale)."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "finite-threshold"))
from ramp_constants import C, I, SCALE, exp_point, interval, log_bounds, power, require


def box(left, right):
    return I(interval(left).lo, interval(right).hi)


P = box("7.14", "7.141")
GAMMA = 1-1/P
M, F = Q(".776"), Q("1.776")
D, U, LENGTH = Q(1, 6), Q("1.86"), Q("3.32")
OVERLAP = 12*C
CUT = 1/(1+OVERLAP)
ALPHA, PAYMENT = Q(".70"), Q("11.14")
CHORD, REBATE = Q(".025"), Q(".20")
BASE = 1+D+U*M+CHORD
FEES = (Q("3.334"), Q(".112"))


def check_tangent(weight, point, limit):
    # The tangent at point to weight*D(z)-z.
    z = interval(point)
    r = I(exp_point(-z.hi).lo, exp_point(-z.lo).hi)
    v = 1+(U-1)*r
    m = M-(z+U-v)/LENGTH
    require(m.lo > 0, "tangent lies on the positive branch")
    value = weight*(U*M-z-r*v*m)-z
    slope = weight*(-1+r*(2*v-1)*m+r*v*v/LENGTH)-1
    intercept = value-z*slope
    require(slope.hi < 0 and intercept.hi < interval(limit).lo,
            f"failed marginal bound at {point}")
    print("tangent", point, "intercept upper bound x1e-12:",
          -((-intercept.hi*10**12)//SCALE))


def check_constants():
    require((C-Q(".6931")).lo > 0 and (C-Q(".6932")).hi < 0, "log 2")
    require((U-1-C-D).lo > 0 and 0 < D < Q(".6931"), "prefix factor")
    require(M+1 == F and (log_bounds(interval(F))-C).hi < 0, "slope")
    require((M-log_bounds(interval(F))-REBATE).lo > 0, "shifted correction")
    require(interval(".107").hi < CUT.lo < CUT.hi < interval(".108").lo,
            "location of the breakpoint")
    check_tangent(OVERLAP, Q(".4791"), FEES[0])
    check_tangent(interval(1), Q(".208"), FEES[1])
    require((4*C*M-F).hi < interval(".38").lo, "first curvature")
    require((4*C*M-F/(1-CUT)).hi < interval(".17").lo, "second curvature")
    require(Q(".38")*Q(".108")/2 < CHORD, "first chord")
    # (lambda-.107)(.5-lambda) <= .29 lambda, by the discriminant.
    require(Q(".317")**2 < 4*Q(".107")/2 and Q(".17")*Q(".29")/2 < CHORD,
            "second chord")

    # z<=.5, so Z<=1/128.
    require(P.lo > 7*SCALE and (1-GAMMA-Q(".14")).lo > 0, "p, 1/p")
    require(Q(".14")/(2*Q(129, 128)**2) > Q(1, 16), "a")
    require(ALPHA*PAYMENT-1 > 6, "sZ")
    require(BASE+max(FEES)+2*F*Q(".6932") < 9, "charge")
    require((F/CUT).hi < 17*SCALE and 12*C.hi < 9*SCALE, "w, log 4096")
    require(Q(9+17*9, 128) < 6, "tail")
    print("PASS: price, chords, 0<z<=1/2")


def endpoint(ratio, fee, f):
    stretch = power(interval(2), 2*ratio)
    first = BASE+fee+F*(1-ratio)*f/ratio
    require(f.lo >= 0 and first.lo > 0, "positive charges")
    return ratio, stretch, first


ENDPOINTS = (
    endpoint(CUT, FEES[0], log_bounds(1-CUT)+2*C*CUT),
    endpoint(interval(Q(1, 2)), FEES[1], interval(0)),
)


def secant(x, g):
    return (power(1+x, g)-1)/(g*x)


def upper_cost(a, projection, weight, mass, slope, is_log):
    # cost(b) is either weight*log(mass/(a+Db)) or weight-slope*(a+Db).
    if is_log:
        delta = weight-2*a
        require(delta.lo > 0, "log maximum")
        stationary = 2*a*a/(projection*delta)
        def cost(b):
            return weight*log_bounds(mass/(a+projection*b))
    else:
        stationary = 2*a/(slope*projection)
        def cost(b):
            return weight-slope*(a+projection*b)
    critical = I(min(SCALE, stationary.lo), min(SCALE, stationary.hi))
    return max((cost(0)-a*OVERLAP).hi, cost(1).hi,
               (cost(critical)+2*a*log_bounds(critical)).hi)


def margins(left, right):
    z = box(left, right)
    Z = power(z, P)
    X = power(1+1/Z, GAMMA)
    h = I(secant(Z.high(), GAMMA.low()).lo,
          secant(Z.low(), GAMMA.high()).hi)
    a = (1-h).low()
    projection = ((1-ALPHA)*X).low()
    require(min(a.lo, h.lo, projection.lo) > 0, "domain")
    s = ALPHA*PAYMENT*X/z-1/Z
    result = []
    for ratio, stretch, first in ENDPOINTS:
        budget = (s-h.high()*first).lo
        m = 1-h.low()*(1-ratio)
        u = (m*stretch).high()
        w = (F*m/ratio).high()
        slope = (F/(ratio*stretch)).low()
        linear = upper_cost(a, projection, w, u, slope, False)
        logarithmic = upper_cost(a, projection, w, u, slope, True)
        result.append(budget-max(0, linear, logarithmic-(REBATE*h).lo))
    return result


def verify(refine):
    check_constants()
    count = 430*2**refine
    left, right = Q(".5"), Q("2.65")
    knots = [left+j*(right-left)/count for j in range(count+1)]
    require(knots[0] == left and knots[-1] == right, "whole domain")
    gaps = [margins(l, r) for l, r in zip(knots, knots[1:])]
    worst = tuple(map(min, zip(*gaps)))
    require(min(worst) > 0, f"unverified endpoint {worst}/{SCALE}")
    print("PASS:", count, "closed boxes; endpoint gaps lower bounds x1e-12:",
          *(x*10**12//SCALE for x in worst))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=range(3), default=0)
    verify(parser.parse_args().refine)
