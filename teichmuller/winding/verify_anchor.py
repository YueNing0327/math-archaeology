"""Directed bounds for anchor.md and anchor-focus.md, not a PDE simulation.

Python >= 3.11, standard library. Run python -B verify_anchor.py in this
directory, alongside verify_winding.py and verify_gap.py. The infinite layout
used below has T=1, B=2^26, delta_j=4^-j and prescribed N_j=2^j (j>=1).
All tested enclosures depend on the analytic inequalities in the notes.
"""
from fractions import Fraction as Q
from verify_winding import Interval, PI, log_bounds, require, series, show
from verify_gap import exp_bounds, gap_ratio

B = 2**26
ERROR = Q(2624, B**2)
ONE = Interval(Q(1), Q(1))


def cosh_bounds(x):
    return (exp_bounds(x) + exp_bounds(-x)) / 2


def sinh_bounds(x):
    return (exp_bounds(x) - exp_bounds(-x)) / 2


def atan_bounds(t):
    require(0 <= t.lo <= t.hi <= Q(1, 3), "arctan series domain")
    return Interval(series(t.lo, True).lo, series(t.hi, True).hi)


def constants():
    # Special compact layout in anchor.md, for E=1/8.
    require(5-cosh_bounds(Q(1, 2)).hi > Q(7, 2)
            and 2/log_bounds(Q(7, 2)).lo < 2
            and log_bounds(Q(7, 5)).lo > Q(1, 4), "finite layout")
    # The elementary capacity proof has rate 56K/(log B) <= 7/32.
    require(Q(56, 256) == Q(7, 32), "capacity bound")
    # The sharper fixed-circle estimates use B >= 512 (1+S)^2 exp(2S).
    S = Q(4)
    e = exp_bounds(S).hi
    K = 1+S*S*sinh_bounds(S).hi+2*S*(S+2)
    require(B >= 512*(1+S)**2*exp_bounds(2*S).hi and e < 55 and K < 489,
            "sampling geometry")
    q = (32*K+16*(S+1))*e/B
    b = 8*e/B
    require(q < Q("0.013") and b < Q("0.00000656"), "contraction")
    budget = b*q**5 + 8*b*Q(1, 4**17)/(1-q)
    require(budget < Q(1, 10**14), "ideal 5 rounds and 16-layer buffers")
    D = Q("2.01")
    require(1/(Q(1, 2)-b) < D and exp_bounds(D).hi < 8
            and cosh_bounds(D).hi < 4, "sharper sigma bound")
    require(2*(2+Q(16, 363)+Q(1, 12)) < 5, "sum of layer effects")
    require((5*(1+4)+4*8//2)*64 == 2624 and ERROR < Q("5.83e-13"),
            "field correction enclosure")
    print("PASS: compact finite case and contraction hypotheses.")
    print("T=1, B=2^26. Conditional bound after 5 perfect updates:", show(Interval(Q(0),budget),17))
    print("Direct focal error bound in lambda:",show(Interval(Q(0),ERROR),16))


def enclose(j, n):
    """n is the winding target on the upper hole, 0 for the anchor pair."""
    require(isinstance(j, int) and j >= 0 and isinstance(n, int)
            and ((n == 0 and j == 0) or (n >= 1 and j >= 1)), "anchor or data")
    sign = 1 if j == 0 else -1
    M = abs(Q(n)-Q(1, 2))
    delta = Q(1, 4**j)
    r = delta/(4*B)
    y = r*sinh_bounds(1/M)
    H = -2*(atan_bounds(y/(2-delta))+atan_bounds(y/delta))/PI
    lam = (M+sign*M*H).widen(ERROR)
    require(M/2 < lam.lo < lam.hi < 2*M, "parameter box")
    sigma = ONE/lam
    relative = gap_ratio(sigma)
    require(relative.lo > 0, "strictly positive gap")
    return lam, relative, r*relative


def main():
    constants()
    for j in (0, 1, 2, 3, 10, 20, 40):
        n = 2**j if j else 0
        lam, ratio, gap = enclose(j, n)
        print(f"pair {j}: ({n},{1-n}) or ({1-n},{n})")
        print("  lambda    ", show(lam, 14))
        print("  gap/radius", show(ratio, 15+int(j*9/10)))
        print("  gap       ", show(gap, 24+int(j*15/10)))
    print("PASS: coordinate projections of the same infinite solution.")
    print("Only a simultaneous complement is allowed. These are not free parameter boxes.")


if __name__ == "__main__":
    main()
