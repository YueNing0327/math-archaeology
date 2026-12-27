"""Exact constants for bad.md. Run with python -B verify_bad.py.

This verifies the auxiliary bounds and the explicit p=13.1 negative control;
the small-f rectangle inequality is an identified analytic hypothesis.
No floating point, external packages, or sampled parameter grids.
"""

from fractions import Fraction as Q

P = Q(131, 10)
G = 1 - 1/P
A = Q(31, 20)
Y = Q(2, 5)
SMALL = Q(1, 8)
SPLIT = Q(1, 5)
LARGE = Q(3, 10)
# Affine majorants of omega, as (intercept, slope).
LOW = (Q(47, 100), Q(12, 5))
HIGH_LEFT = (Q(3, 5), Q(29, 20))
HIGH_RIGHT = (Q(41, 50), Q(7, 20))


def require(ok, name):
    if not ok:
        raise ArithmeticError(name)


def log1p_upper(t):
    """Upper bound for log(1+t) via four terms of 2*atanh(t/(2+t))."""
    w = t/(2+t)
    require(0 <= w < 1, "log domain")
    return 2*(sum(w**(2*k+1)/(2*k+1) for k in range(4))
              + w**9/(9*(1-w*w)))


def check_integral():
    for t, income, slope in ((Q(3, 5), Q(3, 2), A), (Q(1), Q(2), G)):
        z = 1/(1+t)
        upper = G*(log1p_upper(t) + sum((1-z**k)/k for k in range(1, 13))
                   + (1-z**12)/120)
        derivative = G*((1-z**13)/t + z**13/10)
        require(0 < derivative <= slope, ("integral slope", t))
        require(upper - t*derivative <= income, ("integral intercept", t))
    print("PASS: H(t) <= 3/2 + (31/20)t, H(t) <= 2 + (121/131)t")


def check_omega():
    for c, b in (LOW, HIGH_LEFT, HIGH_RIGHT):
        require(0 < b < P-1, "interior tangent")
        z_limit = (c+b-G)/(G*b)
        # At the unique critical point z=1-v, z^(121/10)=b/(P-1).
        require(z_limit > 0 and z_limit**121 >= (b/(P-1))**10,
                ("affine omega bound", c, b))
    print("PASS: three affine majorants of omega on [0,1]")


def below_budget(f, bound):
    """For 0 < f <= 1/2, test bound < (108*f**2)**(1/3) - 4*f."""
    require(0 < f <= Q(1, 2), "budget branch")
    return (bound + 4*f)**3 < 108*f*f


def check_reduction():
    require(1-SMALL > Y and 1-LARGE > Y, "second-case domain")
    require(A*SMALL < Y/2, "small-f top endpoint")
    require(1-LARGE-Y > 0 and Y*G <= A*(1-LARGE-Y), "tail increment")
    require(below_budget(SMALL, 5*SMALL), "p <= 6, decreasing T(f)/f")
    # (p-1)*(7/8)**p is log-concave on [6, P]; check both endpoints.
    require(5*(1-SMALL)**6 >= A, "small-f derivative at p=6")
    require(P < 14 and (P-1)*(1-SMALL)**14 >= A, "small-f derivative at p=P")
    require((1-LARGE)*LOW[1] >= A, "low-endpoint maximizer v=f")
    require(below_budget(LARGE, G), "large-f cutoff")
    print("PASS: y endpoint reduction; small-f derivative and large-f cutoff")


def check_middle():
    cases = (
        (SMALL, LARGE, LOW, Q(0), Q(0)),
        (SMALL, SPLIT, HIGH_LEFT, A, -Y/2),
        (SPLIT, LARGE, HIGH_RIGHT, A, -Y/2),
    )
    for lo, hi, (c, b), linear, constant in cases:
        # T''(f) = -4/(3 * 2**(1/3) * f**(4/3)).
        require((2*b)**3 * 27 * 2 * hi**4 <= 4**3,
                ("concavity of budget minus majorant", lo, hi))
        for f in (lo, hi):
            bound = (1-f)*(c+b*f) + linear*f + constant
            require(below_budget(f, bound), ("budget endpoint", lo, hi, f))
    print("PASS: three concavity checks and six exact budget comparisons")


def check_negative_control():
    f, y = Q(2, 25), Q(1, 100000)
    u, v = y, f-y
    require(0 < y <= 1-f and u+v == f and v > 0, "negative-control domain")
    require(G*sum((1-Q(1, 2)**k)/k for k in range(1, 13)) > 2,
            "H_P(1) > 2")
    lower = (1-f)*G*(1-(1-v)**13*(1-v/10))
    require((lower+4*f)**3 > 108*f*f, "negative control did not violate budget")
    print("PASS: p=131/10 alone fails at f=2/25, u=y=1/100000")


if __name__ == "__main__":
    check_integral()
    check_omega()
    check_reduction()
    check_middle()
    check_negative_control()
