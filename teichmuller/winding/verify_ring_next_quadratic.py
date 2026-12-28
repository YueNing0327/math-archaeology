"""Integer and rational checks for ring-next-quadratic.md.

Python 3.11+, standard library. Run beside verify_winding.py.
Finite checks of identities and explicit constants, not a test of convergence.
"""
from fractions import Fraction as Q
from math import isqrt

from verify_winding import Interval, PI, log_bounds, require, show


UNIT = 10**24
TERMS = 65536


def root_floor(value):
    return isqrt((value.numerator*UNIT**2)//value.denominator)


def root(value):
    low = root_floor(value)
    return Interval(Q(low, UNIT), Q(low+1, UNIT))


def logarithm(value):
    return Interval(log_bounds(value.lo).lo, log_bounds(value.hi).hi)


def euler_constant():
    n = 4096
    total = sum(UNIT//j for j in range(1, n+1))
    approx = Interval(Q(total, UNIT), Q(total+n, UNIT))-log_bounds(n+Q(1, 2))
    return Interval(approx.lo-Q(1, 24*n*n), approx.hi)


def series_constants(c, euler):
    """Enclose (10) and (12) at n=0.

    In the tail of E_x(s), replace each integral minus sample by
    (s-1/2)*(f(j)-f(j+1)). The error is at most f'(j+1)-f'(j)
    by subtracting the chord on [j,j+1] and bounding the chord gap.

    For the width series subtract 4*x*j^(-3/2) from each paired term.
    For j>=16, write each denominator as j*(1+t)^2; |t|<=1/sqrt(j).
    The error in (1+t)^(-2) - (1-2t) is <=7/j, and replacing the
    sqrt(j+s)-sqrt(j) correction in t costs <=1/j per term. Thus the
    paired remainder is bounded by 20/j^2, summed from j=N.
    """
    d = Q(5, 4)-c
    x = root(c)
    n = TERMS
    require(n >= 16 and isqrt(n)**2 == n, "tail range")
    root_n = isqrt(n)
    main = 2*x*(-euler-log_bounds(c))+Interval(1, 1)/(2*x)
    integral = -2*x*logarithm(Interval(root_n, root_n)/x+1)+2*root_n
    total = 0
    width = 0
    x_floor = root_floor(c)
    for j in range(n):
        pos = root_floor(j+c)
        neg = root_floor(j+d)
        total += UNIT**2//(pos+x_floor) + UNIT**2//(neg+x_floor)
        if j:
            width += UNIT**3//(pos-x_floor)**2
        width -= UNIT**3//(neg+x_floor)**2
    # All f denominators exceed 1, width denominators exceed 0.4.
    # The fixed-point input error is <=2/UNIT; use the derivative of
    # the reciprocal (squared, for width) and add one for rounding.
    require(root_floor(1+c)-x_floor > UNIT*2//5+2, "positive-side denominator")
    require(2*x_floor > UNIT, "sum denominator")
    sums = Interval(Q(total-8*n, UNIT), Q(total+8*n, UNIT))
    first = main+2*integral-sums
    first += Interval(Q(1, 4), Q(1, 4))/(x+root_n)
    first = first.widen(Q(1, n*root_n))
    diff = Interval(Q(width-200*n, UNIT), Q(width+200*n, UNIT))
    tail = 4*x*Interval(Q(2, root_n), Q(2, root_n)+Q(1, n*root_n))
    second = Q(3, 2)*(diff+tail).widen(Q(20, n-1))
    return main, first, second


def check_constants():
    euler = euler_constant()
    require(Q(".577") < euler.lo <= euler.hi < Q(".578"), "Euler constant")
    require(1 < PI.lo**2/6 < PI.hi**2/6 < 2, "first harmonic dominates")
    require(Q(".761034")+root(Q(2)).lo*PI.lo**2/6 > Q("3.08") and
            Q("1.189075")+PI.hi**2/6 < Q("2.84"), "ranking reversal")
    expected = (
        (Q(1, 2), ".86", ".88", "1.189074", "1.189075", "11.89", "11.90"),
        (Q(5, 8), ".45", ".48", ".761034", ".761035", "13.57", "13.58"),
        (Q(3, 4), ".07", ".09", ".343724", ".343726", "15.17", "15.18"),
    )
    for c, lo, hi, flo, fhi, slo, shi in expected:
        main, first, second = series_constants(c, euler)
        require(Q(lo) < main.lo <= main.hi < Q(hi), ("main comparison", c))
        require(Q(flo) < first.lo <= first.hi < Q(fhi), ("first correction", c))
        require(Q(slo) < second.lo <= second.hi < Q(shi), ("pair width", c))
        print("c =", c, "first:", show(first, 10), "pair width:", show(second, 7))
    require(2*root(Q(3, 2)).hi/24+1/(2*root(Q(3, 2)).lo) < Q(".52"),
            "n>=1, c=1/2")
    require(1/(2*root(Q(13, 8)).lo) < Q(".40"), "n>=1, c>=5/8")


class Side:
    def __init__(self, k, z, reverse):
        self.k = k
        self.m = k//2
        b = self.m % 2
        self.e = -b if reverse else b
        self.h = 2-z if reverse else z

    def numerator(self, j):
        return 4*j*(j-self.e)-self.h*(self.m+self.e-2*j)

    def count(self, j):
        return (self.numerator(j)+2*self.k)//(4*self.k)

    def delta4(self, j):
        return 4*self.k*self.count(j)+2*self.k-self.numerator(j)

    def slope2(self, j):
        return 4*j-2*self.e+self.h

    def height(self, i):
        # k times the primitive.
        j, odd = divmod(i, 2)
        return 2*self.k*self.count(j)-2*j*(j-self.e)+odd*(self.m+self.e-2*j)

    def difference(self, j, p):
        return self.count(j+p)+self.count(j-p)-2*self.count(j)


def check_words():
    checked = 0
    for k in list(range(65, 406, 2))+[1001, 4097]:
        m = k//2
        for z in (0, 1):
            right = Side(k, z, False)
            left = Side(k, z, True)
            for j in range(m+1):
                require(left.count(j) == right.count(m-j)-right.count(m)+j,
                        (k, z, j, "reflected counts"))
                require(left.height(2*j) == right.height(k-2*j), "even reflection")
                require(left.height(2*j+1) == right.height(k-2*j-1), "odd reflection")
                if z and j+m % 2 <= m:
                    require(left.count(j) == right.count(j+m % 2), "centered symmetry")
            for side in (right, left):
                for j in range(m//2+1):
                    delta = side.delta4(j)
                    require(0 < delta <= 4*k, "distance to next threshold")
                    for p in range(1, isqrt(k//5)+1):
                        # v_p in (-1,1/2); use the negative test only
                        # when its lower bound is > -1/2 as in the note.
                        n = (p*side.slope2(j)+k)//(2*k)
                        twice_d = p*side.slope2(j)-2*n*k
                        cost = delta+2*abs(twice_d)
                        val = side.difference(j, p)
                        require((val == 2) == (cost <= 4*p*p), "double carry")
                        if delta < 2*k:
                            require((val == 0) == (4*p*p+2*abs(twice_d) < delta),
                                    "missed carry")
                        if val == 2:
                            require(16*p**4+p*p >= (2 if z else 4)*k, "threshold")
                        checked += 1
    print("Two-sided finite carry tests:", checked)


def check_resonances():
    families = 0
    for p in range(12, 1025):
        if p % 2 == 0:
            z = 0
            k, j = 4*p**4-6*p*p+1, p*(2*p*p-3)
            expected = (0, -2, 4*p*p-6)
        elif p % 4 == 3:
            z = 1
            k, j = ((16*p*p-11)*p*p+1)//2, ((16*p*p-11)*p+1)//4
            expected = (1, -1, 4*p*p-2)
        else:
            continue
        side = Side(k, z, False)
        d2 = p*side.slope2(j)-2*k
        require((side.e, d2, side.delta4(j)) == expected, ("resonant data", p))
        require(j <= k//4 and 100*p*p <= k and
                side.delta4(j)+2*abs(d2) <= 4*p*p, "first resonance")
        require(side.count(j+1)-side.count(j) == 1 and
                side.count(j)-side.count(j-1) == 0, "trough position")
        for n in range(1, min(25, p//3)):
            require(side.difference(j, n*p) == 2, (p, n, "higher resonance"))
        families += 1
    print("Explicit family members:", families)


if __name__ == "__main__":
    check_constants()
    check_words()
    check_resonances()
    print("PASS: finite and directed checks; no extrapolation to the optimizer.")
