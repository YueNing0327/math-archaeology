"""Exact rational enclosures for the gluing example. Python 3.10+, standard library.

No assertions depend on transcendental library functions. This checks finite
inequalities in the example, not the asymptotic estimates or existence theorem.
"""
from fractions import Fraction as Q
from math import isqrt

SCALE = 10**22


def require(condition):
    if not condition:
        raise ArithmeticError("inequality not certified")


def positive_log_bounds(value):
    """Enclose log(value) via 2 atanh((value-1)/(value+1))."""
    value = Q(value)
    require(1 <= value <= 16)
    z = (value - 1) / (value + 1)
    power = z
    low = Q(0)
    for k in range(1, 521, 2):
        low += 2 * power / k
        power *= z*z
    high = low + 2 * power / (521 * (1-z*z))
    return low, high


def outward(low, high):
    return Q(low*SCALE // 1, SCALE), Q(-((-high*SCALE) // 1), SCALE)


def root_bounds(x):
    x = Q(x)
    require(x > 0)
    floor = isqrt(x.numerator*SCALE*SCALE // x.denominator)
    return Q(floor, SCALE), Q(floor+1, SCALE)


def exp_bounds(x):
    """Use a positive series and the geometric bound on its tail."""
    x = Q(x)
    if x < 0:
        low, high = exp_bounds(-x)
        return 1/high, 1/low
    require(x <= 5)
    low = term = Q(1)
    for k in range(1, 51):
        term *= x/k
        low += term
    high = low + term*x/51 / (1-x/52)
    return low, high


def threshold(ratio):
    ratio = Q(ratio)
    require(ratio > 1)
    lo, hi = outward(*positive_log_bounds(ratio))
    lo /= 1 - 1/ratio
    hi /= 1 - 1/ratio
    require(lo > 1)
    # alpha * exp(1-alpha) decreases on [1,infinity).
    return outward(hi * exp_bounds(1-hi)[0], lo * exp_bounds(1-lo)[1])


def show(label, low, high):
    n = 10**12
    print(f"{label:30s} [{low*n//1}, {-((-high*n)//1)}] / 1e12")


def main():
    for ratio in [2, 4, Q(16,3), 8, 9, 16]:
        lo, hi = threshold(ratio)
        show(f"ratio {ratio}", lo, hi)
        require(hi - lo < Q(1, 10**19))
    require(threshold(9)[0] > Q(1,2) and threshold(4)[0] > Q(1,2))
    require(threshold(16)[1] < Q(1,2) and threshold(Q(16,3))[0] > Q(2,3))
    left, right = exp_bounds(-Q(1,100))[0]*2, exp_bounds(Q(1,100))[1]*2
    require(1 < left and right < Q(9,4))
    require(right*2/9 < Q(449,1000))
    show("support lower endpoint", *[2*r for r in exp_bounds(-Q(1,100))])
    show("support upper endpoint", *[2*r for r in exp_bounds(Q(1,100))])
    # a^2=15/(32 log 2); K=a(1−log4)+2/a.
    ll, lu = outward(*positive_log_bounds(2))
    al = root_bounds(15/(32*lu))[0]
    au = root_bounds(15/(32*ll))[1]
    require(2*ll > 1)
    kl = au * (1-2*lu) + 2/au
    ku = al * (1-2*ll) + 2/al
    bl = Q(1515,1000) + al * (ll+Q(1,100))
    bu = Q(1515,1000) + au * (lu+Q(1,100))
    show("K (transport cost)", kl, ku)
    show("beta (witness cost)", bl, bu)
    # Width .999. A sufficiently narrow *fixed* inner cutoff loses
    # at most another 0.0002 in the exponent by continuity.
    margin = kl - bu - Q(2,1000)/al - Q(2,10000)
    rate = margin / (root_bounds(2)[1] * (bu+2*au*lu))
    require(margin > 0 and rate > Q(4,1000))
    print(f"Approximation exponent > {rate*10**9//1} / 1e9 > 0.004")
    # Simpler zero-based example at D=2/3.
    require((Q(5,4)-Q(1,100))*root_bounds(2)[0] > root_bounds(3)[1])
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
