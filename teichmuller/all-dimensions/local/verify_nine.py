"""Proof constants for nine.md: fractional endpoint payment and the high-z budget."""
import argparse
from fractions import Fraction as Q

from verify_lower import box, closed, show
from verify_twelve import slab as verify_scaled_slab
from ramp_constants import C, SCALE, interval, power, require


P = box("6.409", "6.42")
GAMMA = 1 - 1/P
ALPHA, ETA, FACTOR = Q(".415"), Q(".77"), Q("1.506")
OVERLAP = 12*C
PAYMENT = interval("12.24")
ROW = ETA*PAYMENT


def transfer():
    require(8*SCALE < OVERLAP.lo and (PAYMENT-OVERLAP-2).lo > 0, "geometry")
    require(Q(8,3)*Q(1,6) < Q(".5") and 1-2*Q(1,6) > Q(".65"), "chord")
    require(Q(".775284724")*Q("5.42")/5 < Q(".841"), "height loss")
    share = (power((OVERLAP+2)/PAYMENT, P)
             + power(OVERLAP/PAYMENT, P)-power(1/PAYMENT, P))
    require((share-ALPHA).lo > 0, "endpoint coefficient")
    print("admissible share lower bound in units of 1e-12:",
          share.lo*10**12//SCALE)


def slab(left, right):
    return verify_scaled_slab(left, right, exponent=P, factor=FACTOR, eta=ETA,
                              alpha=ALPHA, payment=PAYMENT, entropy=Q(".841"),
                              start=Q("2.3"), overlap=OVERLAP, retained=Q(".65"))


def tail():
    require((ROW-interval("9.4")).lo > 0 and (ROW-interval("9.5")).hi < 0,
            "scaled row")
    require(Q("9.4")**7/64**7 > Q(1,1048576) and (Q("9.5")/Q("2.3"))**7 < 65536,
            "finite x range")
    require((Q("9.5")/64)**5 < Q(1,32) and 64**5 > 10**6, "tail x and t")
    require((GAMMA-Q(".84")).lo > 0 and (GAMMA-Q(".845")).hi < 0, "gamma")
    require(PAYMENT.hi < interval("12.3").lo and PAYMENT.lo > 10*SCALE, "stretch")
    X, Y = Q("1.001"), Q(".969")
    require(Q(32,33) > Y and 1-ALPHA+ALPHA*Y > Q(".98"), "projection")
    h = X/(64*Q(".84"))
    h2 = ALPHA*Q("12.3")*h
    a, N = Q(".97"), Q(".88")
    require(1-FACTOR*h > a and 1-Q(9,8)*FACTOR*h-Q(".841")*h2 > N, "tail entropy")
    require(2*N*(a+Q(".98")) > 2*FACTOR*X, "log branch")
    require(8*N > 2*FACTOR*(2/a-1), "affine branch")
    require(1-ETA/(ALPHA*Q("9.4")**5*Y) > Q(".999"), "s")
    require(ALPHA*Q(".845")/(32*(1+a)) < Q(".01"), "k/u")
    require(FACTOR*ETA*Q(".845") < Q(".999")*Q(".99"), "tail endpoint")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=[0, 1, 2], default=0)
    refine = parser.parse_args().refine
    transfer()
    tail()
    results = [closed(Q(2)**j, Q(2)**(j+1), slab, refine, "height")
               for j in range(-20, 16)]
    low = {key: min(row[2][key] for row in results) for key in results[0][2]}
    show("z=2.3..64", (sum(row[0] for row in results),
                          max(row[1] for row in results), low))
    print("PASS: scaled row, high-z budget and tail constants")


if __name__ == "__main__":
    main()
