"""Scalar certificates for six-normal.md; outward integer intervals, no floats."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache

from verify_seven_next_normal import cover, exponential
from ramp_constants import C, I, SCALE, interval, log_bounds, power, require


D_MIN, D_MAX = Q(".157"), Q(1, 6)
CAP, JOIN, K, U = Q("1.04715"), Q(".535"), Q(".52"), Q("1.86")
P_LOW, P_HIGH = Q("7.91633"), Q("7.916331")
V_LOW, V_HIGH = Q(".111255"), Q(".111256")
JOIN_TIME = 4*log_bounds(interval(1+JOIN))
JOIN_FEE = (1+JOIN)*JOIN_TIME-4*JOIN
RETURN_TIME = 4*C
CAP_TIME = 5*log_bounds(interval(1+CAP))-C
CAP_FEE = (1+CAP)*CAP_TIME - 5*CAP+1
INITIAL_VALUE = Q(".35")/3-Q(".06")/4
INITIAL_SLOPE = Q(".29")
CURVATURE = (JOIN-INITIAL_SLOPE)**2/(2*(INITIAL_VALUE-JOIN+JOIN_FEE))
PLATEAU = 1+(JOIN-INITIAL_SLOPE)/CURVATURE


def positive(x):
    return interval(x).lo > 0


def constants():
    require(positive(C-Q(".6931")) and positive(Q(".6932")-C), "log two")
    require(1+D_MAX+Q(".6932") < U, "length coefficient")
    require(positive(CURVATURE-Q(".518")) and positive(K-CURVATURE),
            "ramp curvature")
    require(positive(PLATEAU-1) and positive(Q("1.475")-PLATEAU), "end of ramp")
    require(positive(JOIN_TIME-PLATEAU) and positive(RETURN_TIME-JOIN_TIME)
            and positive(CAP_TIME-RETURN_TIME), "order of joins")
    require(Q(".35")/3 < Q(1, 8) and (1+JOIN)/4 < Q(".518"), "dual comparison")
    require(Q(".70")-Q(".18") == K and 1+CAP < 5*K and K > Q(".5"), "global bound")
    require(CAP/(2*K) > 1, "exponential budget")
    require(D_MIN/(D_MIN+Q(".6932")) > Q(".18")
            and D_MAX/(D_MAX+Q(".6931")) < Q(".2"), "width split")
    require(D_MIN < Q(".18") and (4*K-1)/Q(".18")+(P_HIGH**2-1)*Q(".82")**6 < 26,
            "width interpolation")
    require(positive(-log_bounds(interval(".6"))-Q(1, 2))
            and 1-1/P_HIGH < Q(3, 4)+D_MIN, "width tail")
    for t, bound, slope in [(1, ".38", 0), ("1.5", ".53", INITIAL_SLOPE)]:
        x = Q(bound)
        require(positive(x*exponential(interval(x))
                         -D_MAX*exponential(interval(t)+D_MAX)), "chord ratio")
        require(K*(1+x)**2 < 1+slope, "chord curvature")
    require(U**2 < 4, "exponential chord")
    print("PASS: joined negative price, curvature, dual and irregular chord")


def negative_price(t):
    """Enclose all smooth expressions meeting the input interval; joins are C1."""
    pieces = []
    if t.lo <= SCALE:
        x = I(max(t.lo, 0), max(t.hi, 0))
        pieces.append((x*x*x*(Q(".35")/3-Q(".06")*x/4),
                       x*x*(Q(".35")-Q(".06")*x)))
    if t.hi >= SCALE and t.lo <= PLATEAU.hi:
        y = t-1
        pieces.append((INITIAL_VALUE+INITIAL_SLOPE*y+CURVATURE*y*y/2,
                       INITIAL_SLOPE+CURVATURE*y))
    if t.hi >= PLATEAU.lo and t.lo <= JOIN_TIME.hi:
        pieces.append((JOIN*t-JOIN_FEE, interval(JOIN)))
    if t.hi >= JOIN_TIME.lo and t.lo <= RETURN_TIME.hi:
        m = exponential(t/4)-1
        pieces.append((4*m-t, m))
    if t.hi >= RETURN_TIME.lo and t.lo <= CAP_TIME.hi:
        m = exponential((t+C)/5)-1
        pieces.append((5*m-1-t, m))
    if t.hi >= CAP_TIME.lo:
        pieces.append((CAP*t-CAP_FEE, interval(CAP)))
    return tuple(I(min(x.lo for x in col), max(x.hi for x in col))
                 for col in zip(*pieces))


def contact():
    require(7 < P_LOW < P_HIGH < 8, "exponent")
    require(Q(5, 4)**7+2*Q(9, 8)**7 < 3+4*P_LOW/5, "two-panel trapezoid")
    require(0 < V_LOW < V_HIGH < Q(1, 8) < Q(".18"), "return branch")
    require((1+CAP)**5 > 4/V_LOW, "contact slope")
    require(positive(log_bounds(interval(10))-JOIN_TIME), "short range")

    def gap_and_slope(v, p):
        y = power(interval(4/v), interval(Q(1, 5)))
        xp = power(interval(1-v), interval(p))
        g = 1-1/p
        gap = 5*(y-1)-1-g*(1-v)*(1-xp)/v
        slope = y-g*((1-xp)/v-p*xp)
        return gap, slope

    gap, derivative = gap_and_slope(V_LOW, P_LOW)
    require(positive(gap-Q(".00000013")), "lower contact price")
    require(positive(Q(".000005")-derivative) and positive(derivative),
            "lower contact slope")
    require(Q(".00000013") > 2*Q(".000005")**2, "strong convexity")
    gap, derivative = gap_and_slope(V_LOW, P_HIGH)
    require(positive(-gap-Q(".00000026")), "upper price witness")
    require(positive(derivative-Q(".000004")), "left slope")
    require(positive(-gap_and_slope(V_HIGH, P_LOW)[1]-Q(".000008")), "right slope")
    print("PASS: R6 in (7.91633,7.916331), v in (.111255,.111256), slope < 2.04715")


@lru_cache(None)
def width_value(v):
    x = interval(v)
    t = -log_bounds(x)+D_MIN*(1-x)/x
    m = (1-1/P_HIGH)*(1-x)*(1-power(1-x, interval(P_HIGH)))
    return (x*(t+negative_price(t)[0])-m).lo


@lru_cache(None)
def rebate_values(beta):
    b = interval(beta)
    extra = D_MAX*(1-b)/b
    xi = I(min(C.lo, extra.lo), min(C.hi, extra.hi))
    price, m = negative_price(-log_bounds(b)+xi)
    excess = I(0, max(0, (m-b).hi))
    return (b-1-log_bounds(b)+price).lo, ((1+xi)*m+excess*excess/2).hi


def ranges(refine):
    def width(l, r):
        return min(width_value(l), width_value(r))-interval(26*(r-l)**2/8).hi

    def rebate(l, r):
        return rebate_values(r)[0]-rebate_values(l)[1]

    require(positive(log_bounds(interval(20))-Q(".95")-(1+C)*CAP), "tiny beta")
    x = Q(".02")
    require((1+D_MAX)*x/(1-x) < 1 and
            (1+D_MAX*x/(1-x))*Q(".35")*((1+D_MAX)/(1-x))**2 < Q(1, 2),
            "near full width")
    cover(Q(".18"), Q(".6"), width, Q(".0002"), refine, "widths")
    cover(Q(".05"), Q(".98"), rebate, Q(".000001"), refine, "first layer")


def marginal():
    def terms(z):
        r = exponential(-interval(z))
        v = 1+(U-1)*r
        return r, v, z+U-v

    def tangent(z, m, mode):
        r, v, t = terms(z)
        if mode == "positive":
            slope, rate = interval(m), interval(0)
        elif mode == "linear":
            slope, rate = m-K*t, interval(K)
        else:
            slope = exponential((CAP_TIME-t)/4)-1
            rate = (1+slope)/4
        require(positive(slope), "positive tangent")
        return U*m-z-r*v*slope, -1+r*(2*v-1)*slope+r*v*v*rate

    limit = Q(".86")
    z = Q(".75")
    val, slope = tangent(z, Q("1.1"), "positive")
    require(slope.hi < 0 and positive(limit-val+z*slope), "positive tags")
    lo, mid, hi = Q(".45"), Q(".90"), Q(".95")
    for z, direction in ((lo, 1), (hi, -1)):
        val, slope = tangent(z, CAP, "linear")
        require(positive(direction*slope) and positive(limit-val), "outside")
    require(U*JOIN-lo < limit, "small initial slopes")
    require(positive(1-terms(lo)[0]*K*4/(1+JOIN)) and 4/(1+JOIN) > Q(5,2),
            "increasing in initial slope")
    require(positive(RETURN_TIME-CAP_TIME+terms(lo)[2])
            and positive(CAP_TIME-terms(mid)[2]-PLATEAU), "before plateau")
    r, v, t = terms(hi)
    require(positive(CAP_TIME-t-1), "ramp lower endpoint")
    require(positive(limit-(U*CAP-mid-r*v*(JOIN-K*(PLATEAU-CAP_TIME+t)))),
            "after plateau")
    require(positive(PLATEAU-CAP_TIME+t), "linear lower bound orientation")
    z = Q(".654")
    val, slope = tangent(z, CAP, "exponential")
    upper = max((val+(end-z)*slope).hi for end in (lo, mid))
    require(upper < interval(limit).lo, "interior tangent")
    print("PASS: marginal drop < .86, central upper x 1e-12 <=", -((-upper*10**12)//SCALE))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=range(3), default=0)
    options = parser.parse_args()
    constants()
    contact()
    ranges(options.refine)
    marginal()


if __name__ == "__main__":
    main()
