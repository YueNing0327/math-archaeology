"""Endpoint transfer, compensation and the two entropy branches in eleven.md."""
import argparse
from fractions import Fraction as Q

from verify_lower import box, closed, show
from verify_twelve import ALPHA, STRETCH, slab as verify_scaled_slab
from ramp_constants import C, SCALE, interval, require


P = box("6.06", "6.08")
GAMMA = 1 - 1/P
ETA, FACTOR = Q(".845"), Q("1.377")
PAYMENT = STRETCH+2
ROW = ETA*PAYMENT


def correction():
    M, d, cap = FACTOR-1, Q(1,6), Q(".694")
    K = (1-M)/Q("5.3")
    require(interval(".693").hi < C.lo and C.hi < interval(cap).lo, "c")
    require(1+d+cap < Q("1.861") and Q("1.861")**2 < Q("5.3"), "constants")
    require(1-K-M-(K+M)*(cap+d) > 0, "increasing curvature bound")
    mass = Q(0)
    for j in range(1,33):
        y = d+cap*j/32
        curvature = max(Q(0), (K*(1+y)**2+(1+2*y)*M-1)/y**2)
        require(curvature < Q(".585"), "curvature cap")
        mass += curvature*cap/32
    require(Q(".585")*(cap+d) < M+(1+d)*K, "mixed cells")
    require(Q("1.861")*(M+K) < 1, "one outside")
    cost = 12*cap*(cap+d)*mass
    require(cost < Q("1.17"), "surcharge")
    require(Q(".775284724")*Q("5.08")/5 < Q(".79"), "height loss")
    require(1-2*d == Q(2,3) and Q(8,3)*d < Q(1,2), "joint entropy")
    print("compression loss / V2, upper bound in units of 1e-9:",
          -((-cost*10**9)//1))


def slab(left, right):
    return verify_scaled_slab(left, right, exponent=P, factor=FACTOR, eta=ETA,
                              payment=PAYMENT, entropy=Q(".79"), start=Q("2.1"))


def tail():
    require((ROW-interval("8.7")).lo > 0 and (ROW-interval("8.8")).hi < 0,
            "scaled row")
    require(Q("8.7")**7/32**7 > Q(1,16384) and (Q("8.8")/Q("2.1"))**7 < 32768,
            "finite x range")
    require((Q("8.8")/32)**5 < Q(1,32) and 32**5 > 10**6, "tail x and t")
    require((GAMMA-Q(".82")).lo > 0 and (GAMMA-Q(".836")).hi < 0, "gamma")
    require(PAYMENT.hi < interval("10.4").lo and PAYMENT.lo > 10*SCALE, "stretch")
    X, Y = Q("1.001"), Q(".969")
    require(Q(32,33) > Y and 1-ALPHA+ALPHA*Y > Q(".98"), "projection")
    h = X/(32*Q(".82"))
    h2 = ALPHA*Q("10.4")*h
    a, N = Q(".94"), Q(".75")
    require(1-FACTOR*h > a and 1-Q(9,8)*FACTOR*h-Q(".79")*h2 > N, "tail entropy")
    require(2*N*(a+Q(".98")) > 2*FACTOR*X, "log branch")
    require(8*N > 2*FACTOR*(2/a-1), "affine branch")
    require(1-ETA/(ALPHA*Q("8.7")**5*Y) > Q(".999"), "s")
    require(ALPHA*Q(".836")/(32*(1+a)) < Q(".01"), "k/u")
    require(FACTOR*ETA*Q(".836") < Q(".999")*Q(".99"), "tail endpoint")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=[0, 1, 2], default=0)
    refine = parser.parse_args().refine
    correction()
    tail()
    results = [closed(Q(2)**j, Q(2)**(j+1), slab, refine, "height")
               for j in range(-14, 15)]
    low = {key: min(row[2][key] for row in results) for key in results[0][2]}
    show("z=2.1..32", (sum(row[0] for row in results),
                          max(row[1] for row in results), low))
    print("PASS: scaled row, high-z budget and tail constants")


if __name__ == "__main__":
    main()
