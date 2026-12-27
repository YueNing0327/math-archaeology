"""Outward continuum checks for the incoming-angle credit in left-turn.md."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "finite-threshold"))
from ramp_constants import I, SCALE, interval, power, require


def radial_check(refine):
    # A single evaluation at h=0.706: Q/c decreases and rho decreases with h.
    h = interval(".706")
    nodes = 256 * 2**refine
    ends = [Q(67, 10) + Q(j, 4) for j in range(11)] + [Q("9.411")]
    q_floor, rho_ceiling = SCALE, 0
    for low, high in zip(ends, ends[1:]):
        p = I(interval(low).lo, interval(high).hi)
        gamma = 1 - 1/p
        q_lower = rho_upper = 0
        # At t=0 the two integrands vanish. Use the monotone factor at the
        # left/right endpoint, integrating the weights t/h and 5t^4 exactly.
        previous = interval(0)
        for j in range(1, nodes+1):
            t = interval(Q(j, nodes))
            r = power(1 + power(h/t, p), -gamma)
            q_lower += (previous * (2*j-1) / (2*nodes**2) / h).lo
            rho_upper += (r * (j**5-(j-1)**5) / nodes**5).hi
            previous = r
        q_floor = min(q_floor, q_lower)
        rho_ceiling = max(rho_ceiling, rho_upper)
    g = interval(".894")
    reserve = 2*power(1-power(g/6, 1/g), g)-1
    require(3*q_floor > SCALE, "Q/c vs 1/3")
    require(rho_ceiling < interval(".78").lo < reserve.lo, "radial discount")
    require(1-Q(1)/ends[-1] < Q(".894"), "gamma cap")
    require(1-Q(1)/ends[0] > Q(".85"), "gamma floor")
    reduced = interval("10.411")*interval(".008")/(interval(".8")*interval(".995"))
    require(power(reduced, interval(".85")).hi < interval(".15").lo, "thin flow")
    credit = interval(".8")*2*power(1-power(interval(".575"), 1/g), g)/g
    require(credit.lo > (1-1/interval("8.411")).hi, "opposite strong rows")
    print("Thin background: credit/U >=", Q(credit.lo, SCALE))
    print((len(ends)-1)*nodes, "rectangles, Q/c >=", Q(q_floor, SCALE),
          "rho <=", Q(rho_ceiling, SCALE), "reserve >=", Q(reserve.lo, SCALE))


def check_obstruction():
    gamma, h = Q(8, 9), Q(".15")
    a = 1/Q("8.411")
    require(20**9 * 513**8 < 10000**9, "first input under h<=2")
    require(Q(512, 513) > Q(".998"), "first coefficient")
    require(Q(".30")*(1-8*h/7)/gamma > Q(".279"), "second coefficient")
    require((1-h*h)/2-gamma*h*h/7 > Q(".48"), "second marginal")
    require((Q("1.001")-Q(".279"))/(Q("1.001")-a) < Q(".825"), "split cap")
    upper = 0
    for j in range(17):
        left, right = Q(j, 20), min(Q(j+1, 20), Q(".825"))
        base = interval((1+Q(".96")*left)/2)
        support = 2*power(1-power(base, 1/gamma), gamma)
        value = interval(a+(Q("1.001")-a)*right) + support*Q(".30")/gamma
        upper = max(upper, value.hi)
    require(upper < interval(".97").lo, "two successive requests")
    print("17 closed intervals: first-edge budget <=", Q(upper, SCALE))


def check_labels():
    # Alphabet 0 = weak outgoing, 1 = strong incoming, 2 = unclassified.
    # Check the directed obstruction on a 4-cycle with the two opposite groups.
    groups = 0
    for labels in product(range(3), repeat=4):
        large = [labels[i] != 0 and labels[(i+1)%4] != 1 for i in range(4)]
        collision = any(large[::2]) and any(large[1::2])
        witness = any(large[i-1] and large[i] and labels[i] == 2 for i in range(4))
        require(collision == witness, "opposite-pair accounting")
        groups += int(not collision)
    require(Q(".119") < Q(".001")+1/Q("8.411"), "minor angular price")
    require(Q(".1") < (1-1/Q("6.7"))*Q(".119"), "weak row")
    print("81 label words:", groups, "covered by the coarse rule")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=(0, 1, 2), default=0)
    check_labels()
    check_obstruction()
    radial_check(parser.parse_args().refine)
    print("PASS: incoming left-endpoint allowance")
