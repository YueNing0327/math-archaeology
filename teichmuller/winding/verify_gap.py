"""Directed scalar bounds for the balanced three-hole gap construction.

Run python -B verify_gap.py (Python 3.11+, standard library, beside
verify_winding.py). No PDE is solved. The rectangles enclose parameters
whose existence follows from the analytic balance and intermediate-value
arguments; arbitrary points in these rectangles need not give the target.
"""
from fractions import Fraction as Q
from functools import lru_cache

from verify_winding import Interval, LOG2, ceiling, log_bounds, require, show


@lru_cache(maxsize=None)
def exp_bounds(x):
    """Enclose exp(x) by Taylor summation, a geometric tail and squaring."""
    x = Q(x)
    y = abs(x)
    levels = 0
    while y > 1:
        y /= 2
        levels += 1
    term = total = Q(1)
    for k in range(1, 57):
        term *= y/k
        total += term
    # From term 57 onward the ratios are <= y/58.
    tail = term*(y/57)/(1-y/58)
    low, high = total, total+tail
    for _ in range(levels):
        low, high = low*low, high*high
    if x < 0:
        low, high = 1/high, 1/low
    # Only this final conversion rounds, outwards. Even exp(-112) stays positive.
    scale = 10**80
    return Interval(Q((scale*low)//1, scale), Q(ceiling(scale*high), scale))


def gamma_bounds(length):
    return exp_bounds(-7*Q(length)/16)


def geometry(length):
    """Outward limits for a/r over the full allowed log(a/r) interval."""
    width = 2*length*gamma_bounds(length).hi
    return Interval(exp_bounds(-width).lo, exp_bounds(width).hi)


def constants():
    # r, gamma and L*gamma all decrease for L>=16, since 1-7L/16<0.
    L0 = Q(16)
    g, r = Q(".001"), Q(".00034")
    require(1-7*L0/16 < 0 and gamma_bounds(L0).hi < g and
            L0*gamma_bounds(L0).hi < Q(".015") and
            exp_bounds(-L0/2).hi < r, "small parameters")
    # b/r = exp(-L/2) cosh(sigma) <= exp(-7L/16);
    # c/b = tanh(sigma) <= min(1,sigma). Also epsilon/r=r <= gamma.
    require(-Q(1, 2)+Q(1, 16) == -Q(7, 16), "edge exponent")
    a_min = exp_bounds(-Q(".03")).lo
    a_max = exp_bounds(Q(".03")).hi
    require(Q(".97") < a_min < a_max < Q("1.04"), "a/r")
    require(a_min-g-r > Q(".969") and a_max+g+r < Q("1.041"),
            "radial bounds for both close circles")
    require(a_min-g-2*r > Q(".968") and 1-Q("1.041")*r > Q(".968")*r,
            "clearance for central and outer estimates")
    require(Q(".969") > Q(".5") > r and 2*r < 1,
            "central collar out to r/2")

    # The logarithmic variation on the pair is at most
    # 2*(b+epsilon)/(.968*r*L). The dipole estimate uses c<=sigma*b.
    base, dipole, residue = Q(".26"), Q("2.1"), Q("4.3")
    require(4/(Q(".968")*L0) < base and 2/Q(".968") < dipole,
            "base and bipolar fields")
    require(max(4+base, dipole) < residue and 4 > base+dipole,
            "remainder and opposite signs on balance faces")
    require(Q(".5")-LOG2.hi/L0 > 0 and
            residue/(Q(".5")-LOG2.hi/L0) < 10, "central flux")
    require(1-dipole*g > 0 and 2*residue/(1-dipole*g) < 9,
            "dipole flux")
    require(1-10*g > 0 and (10+9)/(1-10*g) < 20,
            "relative J bound")
    require(1/(4*(1-10*g))+Q(1, 32) < Q(".285") <
            3/(4*(1+10*g)), "rounding and other central windings")

    # Merged-pair reciprocal capacitance, divided by L. All negative
    # constant terms divided by L are worst at the left endpoint.
    require(-log_bounds(Q(".969")).lo < Q(".04") and
            -log_bounds(1-Q("1.041")*r).lo < Q(".002"),
            "Green kernel distance allowances")
    require((4+base)/2 == Q("2.13") and
            Q(".5")+Q("2.13")*g < Q(".503"), "central weight")
    cap_lower = (1-Q(1, 16)-log_bounds(3).hi/L0
                 -Q(".503")*(Q(".5")+Q(".04")/L0)-Q(".002")/L0)
    require(cap_lower > Q(".61") and Q(".61")/2 > Q(".285"),
            "nonzero pair-current exclusion")
    # M=N-1/2 >= 9/2. Strict opposite J-M signs follow from
    # 0 < 1-21*gamma < 1-20*gamma < 1+20*gamma < 1+21*gamma.
    require(1-21*g > 0 and (1+21*g)/(4*Q(9, 2)) < Q(1, 16),
            "sigma bracket for all N>=5")


def gap_ratio(sigma):
    """g/epsilon = 2(cosh(sigma)-1) = (u-1)^2/u, increasing for u=exp(sigma)>1."""
    u = exp_bounds(sigma.lo).lo
    v = exp_bounds(sigma.hi).hi
    require(1 < u <= v, "positive gap")
    return Interval((u-1)**2/u, (v-1)**2/v)


def prescribed(length, n):
    """Enclosing rectangle, not a claim that every sigma works."""
    L = Q(length)
    require(L >= 16 and n >= 5, "prescribed range")
    M = Q(2*n-1, 2)
    gamma = gamma_bounds(L)
    middle = L/(4*M)
    left = (1+(-21)*gamma)*middle
    right = (1+21*gamma)*middle
    require(0 < left.lo <= left.hi < right.lo <= right.hi <= L/16,
            "sigma face ordering")
    # The ratio estimate holds on the full rectangle. The checks below are stronger
    # than the symbolic signs: they allow independent interval endpoints.
    require((1-20*gamma.hi)*L/(4*left.hi) > M >
            (1+20*gamma.hi)*L/(4*right.lo), "opposite J-M signs")
    sigma = Interval(left.lo, right.hi)
    return sigma, gap_ratio(sigma)


def fixed_gap(length):
    """g/epsilon=1/2 means sigma=log(2); cover both bracketing half-turns."""
    L = Q(length)
    require(L >= 16 and 0 < LOG2.lo < LOG2.hi < L/16 and
            Q(2)+Q(1, 2)-2 == Q(1, 2), "fixed gap")
    gamma = gamma_bounds(L)
    j = Interval((1-20*gamma.hi)*L/(4*LOG2.hi),
                 (1+20*gamma.hi)*L/(4*LOG2.lo))
    # A candidate half-integer N-1/2 is a floor or ceiling of J+1/2,
    # after conversion to the integer label N.
    low = (j.lo+Q(1, 2))//1
    high = ceiling(j.hi+Q(1, 2))
    require(low >= 1 and high == low+1 and
            low-Q(1, 2) < j.lo <= j.hi < high-Q(1, 2),
            "single half-integer bracket")
    return j, (low, high)


def main():
    constants()
    print("PASS: uniform scalar inequalities for L>=16, 0<sigma<=L/16.")
    print("L=16: existence rectangles only; individual points need not work.")
    print("  a/r", show(geometry(16), 16))
    for n in (5, 10, 100, 10**6):
        sigma, gap = prescribed(16, n)
        print(f"  N={n}  sigma {show(sigma, 18)}  g/epsilon {show(gap, 24)}")
        print(f"    target windings {(0, 1-n, n)} / {(1, n, 1-n)}")
    print("g/epsilon=1/2, sigma=log(2): possible candidates after balance.")
    for length in (16, 64, 256):
        j, labels = fixed_gap(length)
        print(f"  L={length}  J {show(j, 16)}  N {labels}")
        print("    up to complement:", [(0, 1-n, n) for n in labels])
    print("PASS: parameter enclosures, not a numerical PDE solution.")


if __name__ == "__main__":
    main()
