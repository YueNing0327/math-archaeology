"""Rational scalar checks for comparator.md. Python 3.11+, standard library.

No PDE solver, geometry sampling or assumed precision in a near tie. The
Fourier equations, symmetry and uniform estimates are proved in the note.
The appendix check concerns a limiting coefficient, not an epsilon cutoff.
"""
from fractions import Fraction as Q


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def exp_bounds(x):
    """Positive Taylor sum through degree 72 and a geometric tail."""
    x = Q(x)
    require(0 <= x <= 20, "exponential argument")
    term = total = Q(1)
    for n in range(1, 73):
        term *= x/n
        total += term
    return total, total+term*(x/73)/(1-x/74)


T0 = Q(20)
RHO = Q(1, 10**8)


def operator_bounds():
    # t>=20, d<=rho=e^(-15t/16). Use rho<=RHO in every denominator.
    r = RHO
    require(exp_bounds(15*T0/16)[0] > 1/r, "rho bound")
    require(2*r < 1 and r*(1+r) < 1, "hole clearance")
    image = 1-r*r*(1+r)
    require((1+r)/image <= 2 and
            (1+r*r*(1+r)**2)/image**2 <= 2, "image parameter and change")
    require(1/(1-r) <= 2 and 2/(1-r)**2 <= 3, "direct parameter and change")
    require(2/(1-2*r)**2 <= 3, "Poisson kernel and change")

    # Per source column: three image and two direct contributions.
    require(3*(3*2+2*2) <= 30 and 3*(3*2+2*3) <= 40, "operator columns")
    require(1/(1-30*r) < 2, "Neumann inverse")
    require(30*2 == 60 and 2*40*2 == 160, "charge deviations")
    require(60+3*2*2 <= 72 and 2*160+3*2 <= 330, "total variation")

    require(1/(1-2*r) <= Q(3, 2), "logarithm Lipschitz bound")
    require(Q(3, 2)*(2+1) <= 5 and Q(3, 2)*(3+2) <= 10, "mean kernels")
    require(5*2 == 10 and 20+800*r <= 25, "mean remainders")
    print("PASS: charge and boundary estimates (5)-(7).")


def support_margin():
    require(exp_bounds(1)[0] > 2 and T0/16 > 1, "log 2 < 1 < t/16")
    a = Q(1, 16)+15*RHO/T0
    lo = (Q(1, 2)-a)/(1+72*RHO)
    hi = Q(1, 2)+a
    require(lo > Q(".437") and hi < Q(".563"), "fixed winding bounds")
    require(Q(".437")-a > Q(".374"), "positive mass on positions 2 and 3")
    require(Q(1, 2)-Q(".374") == Q(".126") and
            (Q(".374")-2*Q(".126"))/2 == Q(".061"), "support direction")
    require(Q(3, 2)*(Q(15, 16)-1/T0) > Q("1.126") and
            Q(3, 2)*(1-1/T0) > Q("1.126"), "other integer vectors")

    require(25*Q(3, 2) < 38 and 330*Q(".563") < 186, "comparison losses")
    # The derivative of (38+186*t)*exp(-13*t/16) has the sign below;
    # the displayed affine expression decreases on the whole half-line.
    require(186-Q(13, 16)*(38+186*T0) < 0, "loss decreasing")
    loss = 8*(38+186*T0)/exp_bounds(13*T0/16)[0]
    require(loss < Q(".00264") and
            (Q(".061")-loss)/(1+72*RHO) > Q(1, 20), "strict gap")
    print("PASS: integer exclusion and strict margin > log(a/b)/20.")


def angle_ranges():
    # Elementary Taylor inequalities sin(x)>=x-x^3/6, cos(x)>=1-x^2/2.
    x, y = Q(".18"), Q(".55")
    z = Q(".30")
    require(2*(x-x**3/6) > 1/exp_bounds(T0/16)[0], "shortest chord")
    require(2*y < Q("1.8") < 2*(1-((y+z)/2)**2/2), "longer chords")
    require(2*x/160 == Q(9, 4000), "comparison constant for angular sums")
    print("PASS: all short-arc inputs satisfy the separation hypothesis.")


def escape_coefficient():
    lo, hi = exp_bounds(4)
    a0, a1 = (lo+1/hi)/2, (hi+1/lo)/2
    b0, b1 = (lo-1/lo)/2, (hi-1/hi)/2
    s0, s1 = Q("1.73205"), Q("1.73206")
    require(s0**2 < 3 < s1**2, "sqrt(3)")
    require(Q("54.61") < 2*a0 <= 2*a1 < Q("54.62"), "close-pair ratio")
    require(4/(3*(1-1/a0)) < 2, "inner collar coefficients, using pi>3")
    lower = (s0*b0/16-Q(3, 2))/(s1*a1)
    upper = (s1*b1/16-Q(3, 2))/(s0*a0)
    require(Q(".03074") < lower <= upper < Q(".03075"), "linear escape")
    print("PASS: appendix coefficient is between 0.03074 and 0.03075.")


if __name__ == "__main__":
    operator_bounds()
    support_margin()
    angle_ranges()
    escape_coefficient()
    print("Analytic scalar checks only; no numerical PDE or asymptotic cutoff.")
