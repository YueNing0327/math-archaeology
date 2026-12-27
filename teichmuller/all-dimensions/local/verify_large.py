"""Large-z slope certificate for m >= 303. Run: python -B verify_large.py

Only the interval arithmetic and log(2) come from ramp_constants. Every closed
z slab is evaluated directly, with the full new p interval in every expression.
"""
import argparse
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "finite-threshold"))
from ramp_constants import C, I, SCALE, interval, log_bounds, power, require

P = I(interval("5.0749").lo, interval("5.1").hi)
GAMMA = 1 - 1/P
ALPHA = Q(7, 20)
A = 12*C
B = power(A, P)
FACTOR = 1 + Q(1, 50)


def slab(left, right):
    z = I(interval(left).lo, interval(right).hi)
    t = power(1/z, P)
    U = power(1+t, GAMMA)
    Y = power((1+t)/(1+B*t), GAMMA)
    r_A = power(1+1/(B*t), -GAMMA)
    # ramp-slack.md (8). No division by 1-epsilon.
    H = FACTOR*(U/z-t)/GAMMA
    h2 = ALPHA*A*(1-r_A)*U/(GAMMA*z)
    D0 = (1-ALPHA)*U + ALPHA*Y
    k = 1-D0
    s = t*(ALPHA*B*Y-1)
    a, M, u = 1-H, 1-9*H/8-21*h2/16, 2-H
    bounds = dict(a=a.lo, D0=D0.lo, M=M.lo, u=u.lo, s=s.lo)
    if min(bounds.values()) <= 0:
        return None
    bounds["monotone"] = (2*M*(a+D0) - FACTOR*u*D0).lo
    bounds["endpoint"] = (s*(u-k) - FACTOR*u*k).lo
    bounds["small_b"] = (s + 8*C*M - FACTOR*u*log_bounds(u/a)).lo
    return bounds if min(bounds.values()) > 0 else None


def verify(refine):
    stack = [(Q(27, 10), Q(64), 0, refine)]
    leaves = depth = 0
    minimum = {}
    while stack:
        left, right, level, extra = stack.pop()
        bounds = slab(left, right)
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
    print("z in [2.7, 64] leaves", leaves, "depth", depth, "lower margins:")
    for name, value in minimum.items():
        whole, decimal = divmod(value * 10**14 // SCALE, 10**14)
        print(f"  {name}: {whole}.{decimal:014d}")


def large_tail():
    # z >= 64: t < 64^-5, 8^5 < B < 9^6. Then Bt < .001 and
    # 1 <= U <= 1+t; 1 >= Y >= 1/(1+Bt) > .999.
    require(Q(9**6, 64**5) < Q(".001") and ALPHA*8**5 > 1000, "B")
    require(1/Q("1.001") > Q(".999"), "Y")
    require(FACTOR*Q("1.001")/(64*Q(".8")) < Q(".021"), "H")
    require(ALPHA*9*Q("1.001")/(64*Q(".8")) < Q(".064"), "h2")
    # D0 is a convex combination of U and Y, so .999 < D0 < 1.001.
    a, u = Q(".979"), Q("1.979")
    M = 1-9*Q(".021")/8-21*Q(".064")/16
    require(M > Q(".892"), "M")
    require(2*M*(a+Q(".999")) > FACTOR*2*Q("1.001"), "monotone")
    # s > .998 alpha Bt, k <= alpha(1-Y) <= alpha gamma Bt by convexity
    # of (1+Bt)^(-gamma). Divide by alpha Bt > 0 before taking bounds.
    require(Q(".998")*(u-Q(".001")) > FACTOR*2*Q(".81"), "endpoint")
    # log(u/a) <= u/a - 1.
    require(8*Q(".69")*M > FACTOR*2*(2/a-1), "small_b")
    print("z >= 64: rational tail comparisons PASS")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=[0, 1, 2], default=0)
    args = parser.parse_args()
    require(GAMMA.lo > interval(".8").hi and GAMMA.hi < interval(".81").lo, "gamma")
    require(C.lo > interval(".69").hi and C.hi < interval(".70").lo, "log 2")
    require(A.lo > 8*SCALE and A.hi < 9*SCALE, "A")
    print("p in [5.0749, 5.1]; lambda=1/50")
    verify(args.refine)
    large_tail()


if __name__ == "__main__":
    main()
