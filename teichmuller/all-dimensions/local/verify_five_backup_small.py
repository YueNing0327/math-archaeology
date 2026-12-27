"""Five-dimensional small-height budget using the six-dimensional geometry tables.

The optional arguments check the budget only; they do not certify the terminal
line, the physical endpoint payment, or the large-height estimate.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q

import verify_six_small as core
from ramp_constants import C, I, SCALE, interval, power, require


P = Q(8)
PAYMENT = Q("11.68")
ALPHA = Q(".65")


def constants(p, payment, alpha):
    # The imported routines use fixed c,d,F and the old dual tables, but no p.
    require(core.M == Q("1.0472") and core.D == Q(".157")
            and core.F == 1+core.M, "price parameters")
    joining = Q(".37")-Q(".22")/3+Q(".52")/2
    require(joining == Q(167,300) and (core.M-joining)/Q("1.851") >= Q(".14"),
            "inherited old-slope bound")
    require(core.CAP == Q("8.69") and core.SMALL == Q(".015"), "overlap split")
    require(7 < p <= 9 and 0 < alpha < 1 and alpha*payment-1 > 6, "parameters")
    require((C-Q(".6931")).lo > 0 and (C-Q(".6932")).hi < 0, "log two")
    a0 = 2*C/core.D
    require(a0.hi < 9*SCALE and (a0*(1-core.SMALL)-core.CAP).lo > 0, "overlap cap")
    require((a0*(1-core.SMALL)+2*core.log_bounds(interval(core.SMALL))).lo > 0,
            "short-branch split")
    # No strict p<8 shortcut: 1/p >= 1/9 is sufficient.
    require(Q(".75")**7 < Q(1, 7) and Q(1, 9)/(2*Q(8, 7)**2) > Q(1, 24),
            "tiny-z intercept")
    require(core.log(core.F) < 1 and Q("1.86")*core.M < 2 and core.F < Q("2.05")
            and 2*C.hi < interval("1.4").lo, "tail constants")
    require(29*Q(1, 7)+Q(3, 10)*core.log(13*7) < 6, "tiny-z charge")
    require(core.GRID[0] == 0 and core.GRID[-1] == core.M and
            all(0 < b-a <= Q(1, 8) for a,b in zip(core.GRID,core.GRID[1:]))
            and Q(1, 8)**2/8 < Q(".002"), "slope interpolation")
    require(core.BREAKS[0] == 2 and 10 in core.BREAKS
            and all(l < r for l,r in zip(core.BREAKS,core.BREAKS[1:])), "k cover")
    require(core.HEIGHTS[0] == Q(".75") and core.HEIGHTS[-1] == Q("2.78")
            and all(l < r for l,r in zip(core.HEIGHTS,core.HEIGHTS[1:])), "z cover")


def height(left, right, p, payment, alpha):
    z = I(interval(left).lo,interval(right).hi)
    argument = power(z,interval(p))
    gamma = interval(1-1/p)

    def secant(x):
        return (power(1+x,gamma)-1)/(x*gamma)

    h = I(secant(argument.high()).lo,secant(argument.low()).hi)
    gap = 1/h-1
    projection = core.down((1-alpha)*power(1+1/argument,gamma))
    income = core.down(alpha*payment*gamma+(alpha*payment-1)*gamma/
                       (power(1+argument,gamma)-1))
    return (core.down(gap),core.up(gap)),projection,income


def verify(refine=0, p=P, payment=PAYMENT, alpha=ALPHA):
    constants(p,payment,alpha)
    width = 2**refine
    count = 0
    worst = Q(100)
    for l,r in zip(core.HEIGHTS,core.HEIGHTS[1:]):
        step = (r-l)/width
        for i in range(width):
            gs,projection,income = height(l+i*step,l+(i+1)*step,p,payment,alpha)
            for g in gs:
                require(g > 0 and projection > 0, "positive budget")
                worst = min(worst,core.margin(g,(1+g)*projection,income))
            count += 1
    require(worst > 0, "strict gap")
    print("PASS: five-dimensional small budget; p =",p,"A =",payment,"alpha =",alpha)
    print("0 < z <= .75, then",count,"closed z slabs through 2.78")
    print("Lower bound on normalized surplus, x1e-12:",worst*10**12//1)
    print("Check the geometry, slope and price compatibility inputs separately.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--refine",type=int,choices=(0,1,2),default=0)
    parser.add_argument("--exponent",type=Q,default=P)
    parser.add_argument("--payment",type=Q,default=PAYMENT)
    parser.add_argument("--alpha",type=Q,default=ALPHA)
    args = parser.parse_args()
    verify(args.refine,args.exponent,args.payment,args.alpha)
