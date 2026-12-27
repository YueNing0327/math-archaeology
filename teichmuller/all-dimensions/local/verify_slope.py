"""Rational certificate for the two-layer slope bounds (standard library).

Run: python -B verify_slope.py [--refine 1]
Every z slab covers the full p interval. tails() checks the rational
comparisons for the analytic estimates outside [1/2, 64].
"""
import argparse
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "finite-threshold"))
import ramp_constants as ramp

I, interval, require = ramp.I, ramp.interval, ramp.require
ALPHA, A, B, G, C = ramp.ALPHA, ramp.A, ramp.B, ramp.G, ramp.C
LAMBDA = Q(1, 1000)
FACTOR = 1 + LAMBDA
SPLIT = Q(5, 2)


def small_slab(h, h2, one_minus_k, s):
    a, D0 = 1-h, one_minus_k-G*h2
    if min(a.lo, D0.lo, h.lo, h2.lo, s.lo) <= 0:
        return None
    extra = h*Q(7, 6) + h2*Q(41, 10) + 128*LAMBDA
    u = (2-h+20*LAMBDA).high()
    amin, dmin = a.low(), D0.low()
    # The first C_b branch gives a convex envelope; check b=0 and b=1.
    first = max(ramp.positive_log_term(u, amin)-(a*A).lo,
                ramp.positive_log_term(u, amin+dmin))
    # The second envelope attains its maximum at the clipped critical point.
    v = 2*amin
    if (u-v).lo <= 0:
        return None
    ratio = (v*amin)/(dmin*(u-v))
    b = I(min(ramp.SCALE, ratio.lo), min(ramp.SCALE, ratio.hi))
    second = (u*ramp.log_bounds(u/(amin+dmin*b)) + v*ramp.log_bounds(b)).hi
    gap = s.lo-extra.hi-max(0, first, second)
    return {"a": a.lo, "D0": D0.lo, "gap": gap} if gap > 0 else None


def large_slab(h, H2, D0, sigma):
    # No normalization by 1-epsilon. Only the first layer gets the extra slope.
    H, kappa = h*FACTOR, 1-D0
    a, M, u = 1-H, 1-9*H/8-21*H2/16, 2-H
    bounds = dict(a=a.lo, D0=D0.lo, M=M.lo, u=u.lo, sigma=sigma.lo)
    if min(bounds.values()) <= 0:
        return None
    bounds["monotone"] = (2*M*(a+D0) - FACTOR*u*D0).lo
    bounds["endpoint"] = (sigma*(u-kappa) - FACTOR*u*kappa).lo
    bounds["small_b"] = (sigma + 8*C*M - FACTOR*u*ramp.log_bounds(u/a)).lo
    return bounds if min(bounds.values()) > 0 else None


def slab(left, right, check):
    # For fixed p, t, U, h and r_A decrease with z, while Y increases.
    t0, U0, Y0, h0, r0 = ramp.values(left)
    t1, U1, Y1, h1, r1 = ramp.values(right)
    t, U, Y = I(t1.lo, t0.hi), I(U1.lo, U0.hi), I(Y0.lo, Y1.hi)
    h, r_A = I(h1.lo, h0.hi), I(r1.lo, r0.hi)
    z = I(interval(left).lo, interval(right).hi)
    h2 = ALPHA*A*(1-r_A)*U/(G*z)
    return check(h, h2, (1-ALPHA)*U+ALPHA*Y, t*(ALPHA*B*Y-1))


def verify(start, end, check, refine):
    stack = [(start, end, 0, refine)]
    leaves = depth = 0
    minimum = {}
    while stack:
        left, right, level, extra = stack.pop()
        bounds = slab(left, right, check)
        if bounds is not None and not extra:
            for name, value in bounds.items():
                minimum[name] = min(value, minimum.get(name, value))
            leaves += 1
            depth = max(depth, level)
            continue
        require(level < 25, f"unverified slab [{left}, {right}]")
        middle = (left+right)/2
        extra -= int(bounds is not None)
        stack.extend([(left, middle, level+1, extra), (middle, right, level+1, extra)])
    print("z in", start, "..", end, "leaves", leaves, "depth", depth, "lower margins:")
    for name, value in minimum.items():
        whole, decimal = divmod(value * 10**14 // ramp.SCALE, 10**14)
        print(f"  {name}: {whole}.{decimal:014d}")


def tails():
    alpha = Q(7, 20)
    require(ALPHA.lo == ALPHA.hi == interval(alpha).lo, "alpha")
    require(A.lo > 8*ramp.SCALE and A.hi < 9*ramp.SCALE, "A")
    # z <= 1/2: Z < 1/32, a > Z/12, h2 < .001, r_A > .999, s > 1.7/Z.
    # D0*q = (1-alpha)z + alpha*A*((1+Z/B)^(1-gamma)-1) > 0.
    require(Q(".19")/(2*Q(33, 32)**2) > Q(1, 12), "small a/Z")
    require(1/(1+Q(1, 32*8**5)) > Q(".999"), "small r_A")
    require(alpha*Q(33, 32)/8**4 < Q(".001"), "small h2")
    require(alpha*8*Q(".999")-1 > Q("1.7"), "small s")
    require(Q(7, 6)+Q("4.1")*Q(".001")+128*LAMBDA < Q("1.3"), "small J")
    # U < 2.02, so U log(U/a) <= 2.02 log(25/Z).
    # Z*(1.3+2.02 log(25/Z)) increases to its bound at Z=1/32.
    require((2+20*LAMBDA)*12 < 25 and 800 < 2**10, "small log")
    require((Q("1.3")+(2+20*LAMBDA)*7)/32 < Q("1.7"), "small tail")

    # z >= 64: t <= 64^-5, 8^5 < B < 9^6, so Bt < .001.
    # 1 <= U <= 1+t; 1 >= Y >= (1+Bt)^(-1) > .999.
    require(Q(9**6, 64**5) < Q(".001") and alpha*8**5 > 1000, "B")
    require(1/Q("1.001") > Q(".999"), "Y")
    require(FACTOR*Q("1.001")/(64*Q(".8")) < Q(".021"), "H")
    require(alpha*9*Q("1.001")/(64*Q(".8")) < Q(".064"), "H2")
    # D0 is a convex combination of U and Y, so .999 < D0 < 1.001.
    a, u = Q(".979"), Q("1.979")
    M = 1-9*Q(".021")/8-21*Q(".064")/16
    require(M > Q(".892"), "M")
    require(2*M*(a+Q(".999")) > FACTOR*2*Q("1.001"), "monotone")
    # sigma > .998 alpha Bt, kappa <= alpha(1-Y) <= alpha gamma Bt
    # by the tangent bound for (1+Bt)^(-gamma). Divide by alpha Bt > 0.
    require(Q(".998")*(u-Q(".001")) > FACTOR*2*Q(".81"), "endpoint")
    # log(u/a) <= u/a - 1.
    require(8*Q(".69")*M > FACTOR*2*(2/a-1), "small_b")
    print("z <= 1/2 and z >= 64: rational tail comparisons PASS")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=[0, 1, 2], default=0)
    args = parser.parse_args()
    require(ramp.P.lo == interval("5.0749").lo and ramp.P.hi == interval("5.076").hi, "p")
    require(G.lo > interval(".8").hi and G.hi < interval(".81").lo, "gamma")
    require(C.lo > interval(".69").hi and C.hi < interval(".70").lo, "log 2")
    print(f"p in [5.0749, 5.076]; lambda={LAMBDA}; small: +20 lambda, +128 lambda")
    verify(Q(1, 2), SPLIT, small_slab, args.refine)
    verify(SPLIT, Q(64), large_slab, args.refine)
    tails()


if __name__ == "__main__":
    main()
