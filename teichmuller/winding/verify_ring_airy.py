"""Airy zero and edge constants for ring-airy.md. Standard library only.

No external zero tables. Use the recessive solution of Y''=xY, positive and
decreasing on x>=0, to bracket its slope at zero via the IVP basis at x=10.
All arithmetic, including the Taylor remainders, is rational.
"""
from fractions import Fraction as Q

from verify_winding import PI, Interval, require, show


def fundamental(x, start, derivative=False):
    """Fundamental series, normalized by a_0=1 or a_1=1, a_2=0."""
    require(abs(x) <= 10 and start in (0, 1), "Taylor range")
    term = x**start
    s = Q(0)
    for n in range(start, 160, 3):
        s += term*n/x if derivative else term
        term *= x**3/((n+3)*(n+2))
    # At and beyond n=160 the absolute ratio is <1/2 even after
    # multiplication by (n+3)/n for the differentiated series.
    error = 2*abs(term*(n+3)/x if derivative else term)
    return Interval(s-error, s+error)


def slope():
    x = Q(10)
    low = -fundamental(x, 0)/fundamental(x, 1)
    high = -fundamental(x, 0, True)/fundamental(x, 1, True)
    require(-1 < low.lo < high.hi < 0, "initial slope")
    return Interval(low.lo, high.hi)


def cubert(x):
    a, b = Q(0), Q(64)
    for _ in range(100):
        c = (a+b)/2
        if c**3 <= x.lo:
            a = c
        elif c**3 >= x.hi:
            b = c
        else:
            break
    require(0 < a**3 <= x.lo < x.hi <= b**3 and b-a < Q(1, 10**16), "cube root")
    return Interval(a, b)


def main():
    s = slope()

    def value(t):
        return fundamental(-t, 0)+s*fundamental(-t, 1)

    a, b = Q("2.33810741045"), Q("2.33810741047")
    require(value(a).lo > 0 and value(b).hi < 0, "zero bracket")
    # On [0,b] the distance between two zeros of Y(-t) is at least
    # pi/sqrt(b) by integration by parts and the Dirichlet Poincare
    # inequality. Three zeros do not fit. Opposite signs at 0,b force
    # an odd number of simple zeros; hence the bracket contains the first.
    require(4*PI.lo**2 > b**3, "root count")
    root = Interval(a, b)
    c, d = Q("4.08794944412"), Q("4.08794944414")
    require(value(c).hi < 0 and value(d).lo > 0, "second zero bracket")
    # Apply the same separation bound on [b,d]; the sign change
    # between the endpoints forces exactly one more zero.
    require(4*PI.lo**2 > d*(d-b)**2, "second root count")
    second = Interval(c, d)
    require(second.hi < 5*root.lo, "same-turn comparison")
    B = 3*PI/2
    first = root/cubert(B*B)
    m = 15*PI/16
    lower = (root+second)*cubert(m*m)/6
    require(first.lo > Q(".83183470") and first.hi < Q(".83183472"), "first site")
    require(lower.lo > Q("2.20059816") and lower.hi < Q("2.20059817"), "constant")
    print("PASS: abs(a1)", show(root, 11), "first site", show(first, 10))
    print("PASS: abs(a2)", show(second, 11))
    print("Explicit lower-bound constant:", show(lower, 10))
    print("Checks analytic constants, not convergence of the champions.")


if __name__ == "__main__":
    main()
