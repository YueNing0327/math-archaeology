"""Directed bounds on the positive-label geometry in six-small-positive.md.

geo(n, R, band, m) returns an exact rational upper bound.  The function does
not sample the continuous variables u,y.  On the compact y interval we use
supporting lines; in u we enclose both contributions separately.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "finite-threshold"))
from ramp_constants import I, SCALE, exp_point, interval, log_bounds, require


M, F, D = Q("1.0472"), Q("2.0472"), Q(".157")
U_EDGES = (Q(0), Q(".12"), Q(".31"), Q(".6932"))
MESH = tuple(Q(i, 8) for i in range(9)) + (M,)
FIRST, SECOND, SHIFT = Q(".52"), Q(".38"), Q(".067")
SWITCH = interval(SHIFT/(FIRST-SECOND))


def constants():
    require(F == 1+M and D+U_EDGES[-1] < Q(".851"), "shape")
    require(exp_point(SCALE).lo*3 > 8*SCALE, "exp(1)")
    # 0<=y<=1: rV H contributes enough curvature to cover A(T).
    require(M-SHIFT-SECOND*Q("1.851") > Q(".276"), "lower H")
    require(Q(".276")+2*SECOND > M*Q(".851"), "concavity")
    # y>=1: right derivative is nonpositive.
    require(SHIFT/(FIRST-SECOND) < 1 and M-SHIFT-SECOND < Q(".601"),
            "large y branch")
    require(1+Q(3, 8)*Q(".851") < Q("1.32"), "large y V")
    require(Q(3, 8)*(Q("1.64")*Q(".601")+SECOND*Q("1.32")**2) < 1,
            "large y derivative")


@lru_cache(None)
def cost(m):
    return (1+m)*log_bounds(interval(1+m))-m


@lru_cache(None)
def log_at(u):
    return log_bounds(interval(u))


@lru_cache(None)
def exp_minus(y):
    t = interval(-y)
    return I(exp_point(t.lo).lo, exp_point(t.hi).hi)


def positive_price(x):
    """Enclose A(x), A'(x) on a nonnegative interval."""
    ex = I(exp_point(x.lo).lo, exp_point(x.hi).hi)
    cap = interval(M)
    slope = I(min(cap.lo, ex.lo-SCALE), min(cap.hi, ex.hi-SCALE))
    exponential = ex-1-x
    tangent = M*x-cost(M)
    if ex.hi <= SCALE+cap.lo:
        return exponential, slope
    if ex.lo >= SCALE+cap.hi:
        return tangent, slope
    return I(min(exponential.lo, tangent.lo), max(exponential.hi, tangent.hi)), slope


@lru_cache(maxsize=50000)
def pieces(u, y):
    """Return D, D_y, T, T_y, A(T), A'(T) for point arguments."""
    r = exp_minus(y)
    v = 1+r*(D+u)
    t = y+(1-r)*(D+u)
    left = M-FIRST*t
    right = M-SHIFT-SECOND*t
    h = I(max(left.lo, right.lo), max(left.hi, right.hi))
    if t.hi < SWITCH.lo:
        minus_slope = interval(FIRST)
    elif t.lo > SWITCH.hi:
        minus_slope = interval(SECOND)
    else:
        minus_slope = I(interval(SECOND).lo, interval(FIRST).hi)
    price, derivative = positive_price(t)
    gap = (1+D+u)*M-y-r*v*h
    gap_derivative = -1+r*(2*v-1)*h+r*v*v*minus_slope
    return gap, gap_derivative, t, v, price, derivative


def point(n, R, m, u, y):
    gap, gap_derivative, t, v, price, derivative = pieces(u, y)
    offset = (1+D)*M+(M-m)*u-cost(m)
    if R:
        offset -= R*log_at(u)
    penalty = m*t+(1-m/M)*price
    penalty_derivative = v*(m+(1-m/M)*derivative)
    value = offset-(1-R+m)*y+n*(gap-penalty)
    slope = -(1-R+m)+n*(gap_derivative-penalty_derivative)
    return value, slope


def fixed_u(n, R, m, u, tol):
    """Bracket the maximum using concavity in y and a supporting line."""
    left, right = Q(0), Q(1)
    value, slope = point(n, R, m, u, left)
    if value.hi-value.lo+max(0, slope.hi) < tol:
        return I(value.lo, value.hi+max(0, slope.hi))
    for _ in range(36):
        middle = (left+right)/2
        value, slope = point(n, R, m, u, middle)
        extra = max(abs(slope.lo), abs(slope.hi))*(right-left)/2
        top = value.hi-((-extra.numerator)//extra.denominator)
        if top-value.lo < tol:
            return I(value.lo, top)
        require(slope.lo > 0 or slope.hi < 0, "unresolved derivative at kink")
        if slope.lo > 0:
            left = middle
        else:
            right = middle
    raise ArithmeticError("insufficient y resolution")


@lru_cache(None)
def bracket(n, R, band, m, refine=0):
    n, R, m = Q(n), Q(R), Q(m)
    require(0 <= n <= 9 and 0 <= m <= M and 0 <= R <= 1, "parameter range")
    require(band in (0, 1, 2) and (band or R == 0), "log at zero")
    require(refine in (0, 1, 2), "refinement")
    left, right = U_EDGES[band:band+2]
    # Target upper-minus-lower bound of .005 on each box.
    tol = SCALE//(200*2**refine)
    def fixed(x):
        return fixed_u(n, R, m, x, tol//8)
    end = fixed(right)
    if not R:
        return end
    low = max(end.lo, fixed(left).lo)
    stack = [(left, right, end)]
    upper = low
    while stack:
        l, r, val = stack.pop()
        top = val.hi+(R*(log_at(r)-log_at(l))).hi
        if top-low < tol:
            upper = max(upper, top)
            continue
        require(r-l > Q(1, 2**30), "insufficient u resolution")
        mid = (l+r)/2
        test = fixed(mid)
        low = max(low, test.lo)
        stack.extend(((l, mid, test), (mid, r, val)))
    return I(low, upper)


@lru_cache(None)
def geo(n, R, band, m):
    """Upper bound on the closed u band and all y>=0, returned as Fraction."""
    return Q(bracket(n, R, band, m).hi+1, SCALE)


def verify(refine):
    constants()
    gaps = []
    for n in (0, 1, 9):
        for R, band in ((0, 0), (0, 1), (0, 2), (1, 1), (1, 2)):
            for m in MESH:
                result = bracket(n, Q(R), band, m, refine)
                gaps.append(result.hi+1-result.lo)
                if (n, R, m) == (1, 0, M):
                    require(result.hi < interval(".793").lo, "slope cap")
    require(max(gaps) < SCALE//(200*2**refine), "uniform width")
    print("PASS:", len(gaps), "parameter tuples; maximum gap x1e-12 <=",
          -((-max(gaps)*10**12)//SCALE))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=range(3), default=0)
    verify(parser.parse_args().refine)
