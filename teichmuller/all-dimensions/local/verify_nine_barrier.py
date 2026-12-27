"""Two terminal witnesses for nine-barrier.md. No shape search."""
from fractions import Fraction as Q

from verify_twelve_barrier import exponential
from ramp_constants import C, SCALE, interval, log_bounds, power, require

P = interval("6.408")
D = Q(".16")
L = Q("1.853")


def loss(v):
    return (1-1/P)*(1-v)*(1-power(1-v, P))/v


def main():
    require((1+C+D-L).lo > 0, "mixed constant")
    v = interval(".284")
    t = -log_bounds(v)+D*(1-v)/v
    small = loss(v)-7*(exponential(t/7)-1)
    v = interval(".114")
    u = log_bounds(2/v)
    s = interval("2.75")
    require((u-s).lo > 0 and (D*(1-v)/v-C).lo > 0, "terminal branch")
    ratio = (1-v/2)/(1-exponential(-s))
    require((u-s*ratio).lo > 0, "upper envelope monotonicity")
    large = loss(v)-u-(u-s*ratio)/L-ratio*(7*(exponential(s/7)-1)-s)
    require((small-Q(".00145")).lo > 0 and (large-Q(".00049")).lo > 0,
            "strict incompatibility")
    for name, gap in (("small d", small), ("large d", large)):
        print(name, "gap lower bound x 10^-12", gap.lo*10**12//SCALE)
    print("PASS: obstruction for the compensated price class only.")


if __name__ == "__main__":
    main()
