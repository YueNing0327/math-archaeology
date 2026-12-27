"""A five-dimensional real-row price at p=8, compatible with six-small.md."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import subprocess
import sys

from verify_seven_next_normal import cover, exponential
from verify_six_normal import (
    JOIN_TIME as OLD_JOIN, CAP_TIME as OLD_CAP, CURVATURE as OLD_K,
    PLATEAU as OLD_PLATEAU, JOIN as OLD_J, CAP as OLD_M
)
from ramp_constants import C, I, SCALE, interval, log_bounds, require


D, M, CAP, K = Q(".157"), Q("1.0472"), Q("1.04715"), Q(".52")
P, GAMMA = Q(8), Q(7, 8)
A, B = Q(".37"), Q(".22")/3
TAIL, OFFSET = Q(".38"), Q(".05")
M1, B1 = A-B, A/3-B/4
J = M1+K/2
T = (J+OFFSET)/TAIL
END = (CAP+OFFSET)/TAIL
BT = B1+M1/2+K/8+J*(T-Q("1.5"))
FEE = CAP*END-BT-J*(END-T)-TAIL*(END-T)**2/2


def positive(x):
    return interval(x).lo > 0


def price(t):
    """B(t), B'(t), for positive t, taking the hull at possible joins."""
    require(t.lo >= 0, "nonnegative distance")
    branches = []
    if t.lo <= SCALE:
        branches.append((A*t*t*t/3-B*t*t*t*t/4, t*t*(A-B*t)))
    if t.hi >= SCALE and t.lo <= 3*SCALE//2:
        x = t-1
        branches.append((B1+M1*x+K*x*x/2, M1+K*x))
    if t.hi >= 3*SCALE//2 and t.lo <= interval(T).hi:
        branches.append((BT+J*(t-T), interval(J)))
    if t.hi >= interval(T).lo and t.lo <= interval(END).hi:
        x = t-T
        branches.append((BT+J*x+TAIL*x*x/2, J+TAIL*x))
    if t.hi >= interval(END).lo:
        branches.append((CAP*t-FEE, interval(CAP)))
    return tuple(I(min(x.lo for x in col),max(x.hi for x in col)) for col in zip(*branches))


def constants():
    require(positive(C-Q(".6931")) and positive(Q(".6932")-C), "log two")
    require(1+Q(".6932")+D < Q("1.851"), "horizontal distance")
    require(2*A-3*B == K and 2*A>6*B and 0<TAIL<K, "curvature")
    require(1 < Q("1.5") < T < 3*Q(".6931") < END and 0 < J < CAP < M,
            "order")
    require(CAP > 2*K, "negative exponential budget")
    # Compare with the derivative of the dimension-five full ring cost.
    require(M1 < Q(1,3) and Q(1,3)+Q("1.5")/9 < K and
            J < Q("1.5")/3+Q("1.5")**2/18, "initial ring bounds")
    require(Q(1,3)+Q("1.5")/18 > TAIL and
            TAIL*3*Q(".6932")-OFFSET < 1 and TAIL < Q(1,2), "later ring bounds")

    # Non-initial lines: curvature controlled with the affine intercept.
    for bound, x, m in [(1,Q(".38"),0),(Q("1.5"),Q(".53"),M1)]:
        require(positive(x*exponential(interval(x))-D*exponential(interval(bound+D))),
                "irregular chord ratio")
        require(K*(1+x)**2 < 1+m, "chord curvature")
    require(TAIL*Q("1.851")**2 < 1+J, "late chord curvature")

    # Slope dominates the dimension-six slope everywhere.
    require(A-Q(".35") >= B-Q(".06") > 0, "initial domination")
    require(K*SCALE > OLD_K.hi and M1 > Q(".29") and OLD_J < J and
            positive(Q("1.5")-OLD_PLATEAU), "ramp domination")
    require(positive(OLD_JOIN-T) and positive(OLD_CAP-END) and OLD_M == CAP,
            "join order")
    for point, slope in [(OLD_JOIN,OLD_J),(4*C,Q(1)),(OLD_CAP,CAP)]:
        require(positive(TAIL*point-OFFSET-slope), "late domination")
    # Stronger old-label slope envelope, without changing the previous tables.
    x = Q(".63")
    slope = 2*A*x-3*B*x*x-TAIL
    intercept = A*x*x-B*x**3-TAIL*x
    require(min(intercept-x*slope,intercept+(1-x)*slope)>-Q(".116"),
            "slope floor")
    require((M-J)/Q("1.851")>K-TAIL and Q(".116")-OFFSET < Q(".067"),
            "slope envelope")
    print("PASS: ring, joined price, irregular chords, small-z inheritance")


def loss(v):
    return GAMMA*(1-v)*(1-(1-v)**8)/v


def short():
    require(D/(D+Q(".6932"))>Q(".18") and D/(D+Q(".6931"))<Q(".2"),
            "width cutoff")
    require(Q(5,4)**7+2*Q(9,8)**7 < 3+4*P/5, "two-panel concavity")
    u = log_bounds(2/interval(".1075"))
    v=Q(".1075")
    slope = GAMMA*((1-(1-v)**8)/v-P*(1-v)**8)
    require(positive(log_bounds(interval(10))-Q("2.3")) and
            positive(3-u) and 1+CAP-Q(".003")<slope<1+CAP,"tangent")
    require(positive((1+CAP)*u-loss(v)-FEE-Q(".003")*Q(".7")-Q(".026")),
            "short-line margin")
    require(D<Q(".18") and (4*K-1)/Q(".18")+63*Q(".82")**7 < 26,
            "width interpolation")
    require(positive(-log_bounds(interval(".6"))-Q(".5")) and GAMMA<Q(".75")+D,
            "longest lines")
    print("PASS: short-line support and width tails")


@lru_cache(None)
def width(v):
    t = -log_bounds(interval(v))+D*(1-v)/v
    return (v*(t+price(t)[0]-loss(v))).lo


@lru_cache(None)
def tangential(beta):
    xi = interval(D*(1-beta)/beta)
    xi = I(min(C.lo,xi.lo),min(C.hi,xi.hi))
    base = -log_bounds(interval(beta))
    b,m = price(base+xi)
    penalty = I(0,max(0,(m-beta).hi))
    return (base+beta-1+b).lo, ((1+xi)*m+penalty*penalty/2).hi


def certificates(refine):
    constants()
    short()
    require(positive(log_bounds(interval(20))-Q(".95")-(1+C)*CAP), "tiny beta")
    s = Q(".002")
    require((1+D)*s/(1-s)<1 and
            (1+D*s/(1-s))*A*((1+D)/(1-s))**2<Q(".5"), "large beta")
    def width_gap(l,r):
        return min(width(l),width(r))-interval(26*(r-l)**2/8).hi
    def derivative_gap(l,r):
        return tangential(r)[0]-tangential(l)[1]
    cover(Q(".18"),Q(".6"),width_gap,Q(".0005"),refine,"normal")
    cover(Q(".05"),Q(".998"),derivative_gap,Q(".000000005"),refine,"tangential")


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--refine",type=int,choices=range(3),default=0)
    parser.add_argument("--all",action="store_true",help="Also verify the height budgets and inherited tables.")
    args=parser.parse_args()
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    certificates(args.refine)
    if args.all:
        here=Path(__file__).resolve().parent
        for label in ("six_normal","six_small_slope","six_small_geometry","six_small_positive",
                      "five_backup_small","five_backup_large_height","five_backup_large"):
            script=here/f"verify_{label}.py"
            options=[] if label=="six_small_slope" else ["--refine",str(args.refine)]
            subprocess.run([sys.executable,"-B",str(script),*options],cwd=here,check=True)
    print("PASS: five-dimensional price at p=8" if not args.all else
          "PASS: p=8 in dimension five, all linked scalar certificates")


if __name__=="__main__":
    main()
