"""The new-line rebate in seven-rebate.md. Rational intervals on all beta."""
import argparse
from fractions import Fraction as Q

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "finite-threshold"))
from ramp_constants import C, I, SCALE, interval, log_bounds, require


D = Q(1,6)
LAMBDA = Q("3.32")
M = Q(".776")
QMIN = Q(".774")
TMIN, TMAX = Q(".284"), Q(".285")


def point(beta):
    b = interval(beta)
    y = D*(1-b)/b
    xi = I(min(C.lo,y.lo), min(C.hi,y.hi))
    T = -log_bounds(b)+xi
    reserve = b-1-log_bounds(b)
    return xi, T, reserve


def clipped_slope(t, start, cap, upper):
    x = (t-start)/LAMBDA
    bound = x.hi if upper else x.lo
    return interval(Q(max(0,min(bound, interval(cap).hi if upper else interval(cap).lo)), SCALE))


def slab(left, right):
    xi, t, _ = point(left)
    _, u, reserve = point(right)
    slope = clipped_slope(t,TMIN,M,True)
    trial = clipped_slope(u,TMAX,QMIN,False)
    lower_B = trial*(u-TMAX)-LAMBDA*trial*trial/2
    return reserve+lower_B-(1+xi)*slope-slope*slope/2


def certify(refine):
    require(1/LAMBDA < 1 and TMIN+LAMBDA*M/2 > 1, "curvature, exponent budget")
    require((point(Q(1,10))[2]-(1+C)*M).lo > 0, "small beta")
    require(point(Q(4,5))[1].hi < interval(TMIN).lo, "large beta")
    xi,t,reserve = point(Q(".194"))
    old = (1+xi)*clipped_slope(t,TMAX,QMIN,False)-reserve
    require(old.lo > interval(".20").hi, "old test fails here")
    n = 200*(2**refine)
    low = min(slab(Q(i,n),Q(i+1,n)).lo for i in range(n//10,4*n//5))
    require(low > interval(".0049").hi, "new test")
    print("PASS:",7*n//10,"closed intervals; rebate margin x 1e-12 >=",low*10**12//SCALE)
    print("Old sufficient test fails at .194; gap x 1e-12 >=",old.lo*10**12//SCALE)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=range(3), default=0)
    certify(parser.parse_args().refine)
