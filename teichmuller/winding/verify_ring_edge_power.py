"""Quartic log gas: exact finite checks for ring-edge-power.md.

Find a zero of the polynomial recurrence in the second moment. Certify all
real roots of the resulting position polynomial by disjoint sign brackets.
No floating-point optimizer, external data or special-function library.
"""
from fractions import Fraction as Q
from math import isqrt

from verify_winding import Interval, require, show


def recurrence_factor(n, j):
    return j*(n-2*j+2)*(n-2*j+1)


def coefficients(n):
    """Common positive scaling of the coefficients of P(z)/z^(n mod 2)."""
    m = n//2
    scale = 2**(4*n+90)

    def evaluate(t):
        # scale^j Q_j(t/scale), j=0,...,m+1
        prev, cur = 0, 1
        positive = True
        for j in range(m+1):
            prev, cur = cur, t*cur-recurrence_factor(n, j)*scale**2*prev
            positive = positive and cur > 0
        return positive, cur

    # The search is just a proposal. Opposite signs of Q_(m+1) and the
    # N real roots certified below suffice, without an eigenvalue theorem.
    low, high = 0, n*n*scale
    while high-low > 1:
        t = (low+high)//2
        if evaluate(t)[0]:
            high = t
        else:
            low = t
    require(evaluate(low)[1] < 0 < evaluate(high)[1], "moment bracket")
    moment = Interval(Q(low, scale), Q(high, scale))
    prev, cur = Interval(0, 0), Interval(1, 1)
    scaled = [cur]
    for j in range(m):
        prev, cur = cur, Interval(low, high)*cur-recurrence_factor(n, j)*scale**2*prev
        scaled.append(cur)
    multiplier = 1
    for j in range(m, -1, -1):
        scaled[j] = ((-1)**j*multiplier)*scaled[j]
        multiplier *= 2*scale*j
    return moment, scaled


def roots(n, coeff):
    def sign(x):
        num, den = x.numerator**2, x.denominator**2
        power, lower, upper = 1, coeff[0].lo, coeff[0].hi
        for term in coeff[1:]:
            power *= den
            lower = lower*num+term.lo*power
            upper = upper*num+term.hi*power
        return 1 if lower > 0 else -1 if upper < 0 else 0

    positive = []
    prev, left_sign = Q(0), sign(Q(0))
    require(left_sign != 0, "nonzero constant term after parity reduction")
    for k in range(1, 2*n*(isqrt(n)+1)+1):
        x = Q(k, 2*n)
        right_sign = sign(x)
        if not right_sign:
            continue
        if left_sign != right_sign:
            a, b = prev, x
            for _ in range(49):
                mid = (a+b)/2
                s = sign(mid)
                require(s != 0, "root refinement")
                if s == left_sign:
                    a = mid
                else:
                    b = mid
            positive.append(Interval(a, b))
            if len(positive) == n//2:
                break
        prev, left_sign = x, right_sign
    require(len(positive) == n//2, "too few sign changes")
    center = [Interval(Q(0), Q(0))] if n % 2 else []
    return [-x for x in reversed(positive)]+center+positive


def positive_root(value, degree):
    lo, hi = Q(0), max(Q(1), value)
    for _ in range(90):
        mid = (lo+hi)/2
        if mid**degree < value:
            lo = mid
        else:
            hi = mid
    require(0 < lo**degree <= value <= hi**degree, "radical")
    return Interval(lo, hi)


def verify(n):
    moment, coeff = coefficients(n)
    row = roots(n, coeff)
    A, delta = -row[0], row[1]-row[0]

    def zero(value):
        require(value.lo <= 0 <= value.hi and value.hi-value.lo < Q(1, 10**7),
                "moment identity")

    zero(sum(x*x for x in row)-moment)
    zero(sum(x*x*x*x for x in row)-Q(n*(n-1), 2))
    powers = [delta/(x+A) for x in row[1:]]
    zero(sum(powers)-delta*A*A*A)
    zero(3*sum(t*t for t in powers)
         -delta*delta*(2*moment+2*(n-3)*A*A-A*A*A*A*A*A))
    zero(4*sum(t*t*t for t in powers)
         -2*delta*delta*delta*A*(3*A*A*A*A-2*n+3))
    endpoint = positive_root(Q(8*n, 3), 4)
    scale = positive_root(Q(3, 8*n*(12*n)**4), 12)
    first, gap = (endpoint-A)/scale, delta/scale
    print(n, show(first, 8), show(gap, 8))


if __name__ == "__main__":
    print("N, scaled edge displacement, scaled first gap")
    for size in (2, 3, 5, 8, 16, 31, 32, 64):
        verify(size)
    print("PASS: certified finite quartic rows; no asymptotic claim from sampling.")
