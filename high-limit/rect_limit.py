"""Certify thresholds for rectangular terraces on a directed cycle only.

Run: python -B rect_limit.py [dimensions ...]
Standard library. The float optimizer only suggests narrow brackets.
All printed bounds are certified using integer/rational inequalities.
"""
import argparse
import math
from fractions import Fraction as Q
from functools import lru_cache


SCALE = 10**42
ONE = Q(1)
P_LOW = Q("5.0749425176690577")
P_HIGH = Q("5.0749425176690578")
A_LOW = Q("0.109490044472343")
A_HIGH = Q("0.109490044472344")


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def ceiling(a, b):
    return -((-a)//b)


def fixed(x):
    num = x.numerator*SCALE
    return num//x.denominator, ceiling(num, x.denominator)


def log_core(y):
    # 2 atanh(y), 0 <= y <= 1/3. Keep odd powers in scaled integers.
    require(0 <= y <= ONE/3, "atanh domain")
    lo, hi = fixed(y)
    l2, h2 = fixed(y*y)
    left = right = 0
    for j in range(50):
        left += lo//(2*j+1)
        right += ceiling(hi, 2*j+1)
        lo = lo*l2//SCALE
        hi = ceiling(hi*h2, SCALE)
    # Tail inside the factor 2 <= (9/8)y^101/101 <= y^101.
    return Q(2*left, SCALE), Q(2*(right+hi), SCALE)


LOG2 = log_core(ONE/3)


@lru_cache(maxsize=2048)
def logarithm(x):
    require(x >= 1, "log argument")
    k = x.numerator.bit_length()-x.denominator.bit_length()
    if x < 2**k:
        k -= 1
    lo, hi = log_core((x-2**k)/(x+2**k))
    return lo+k*LOG2[0], hi+k*LOG2[1]


def exponential(interval):
    lo, hi = interval
    require(0 <= lo <= hi <= 32, "exp argument")
    a = fixed(lo/32)[0]
    b = fixed(hi/32)[1]
    lower = upper = t_lo = t_hi = SCALE
    for j in range(1, 45):
        t_lo = t_lo*a//(SCALE*j)
        t_hi = ceiling(t_hi*b, SCALE*j)
        lower += t_lo
        upper += t_hi
    upper += t_hi  # exp tail after 44 terms at most the 44th term on [0,1].
    for _ in range(5):
        lower = lower*lower//SCALE
        upper = ceiling(upper*upper, SCALE)
    return Q(lower, SCALE), Q(upper, SCALE)


def power_b(x, p):
    """Enclose (1-x)^p, 0<x<=1/2."""
    require(0 < x <= ONE/2 and 1 <= p <= 33, "power domain")
    m = int(p)
    f = p-m
    integer = (1-x)**m
    if not f:
        return integer, integer
    # (1-x)^f = 1 - sum of positive terms, ratio at most 1/2.
    lterm, hterm = fixed(x*f)
    lo, hi = SCALE-hterm, SCALE-lterm
    for j in range(1, 150):
        if hterm <= 4:
            break
        num = x.numerator*(j*f.denominator-f.numerator)
        den = x.denominator*f.denominator*(j+1)
        lterm = lterm*num//den
        hterm = ceiling(hterm*num, den)
        lo -= hterm
        hi -= lterm
    # All omitted terms together are bounded by the last included term.
    return Q((lo-hterm)*integer.numerator//integer.denominator, SCALE), \
        Q(ceiling(hi*integer.numerator, integer.denominator), SCALE)


def value_and_slopes(x, p, dimension):
    # Return [G], [(xB)'], [(-rho*b*(1-b^p))'] separately.
    if dimension is None:
        B_lo, B_hi = logarithm(2/x)
        left_lo, left_hi = B_lo-1, B_hi-1
    else:
        m = dimension-1
        # For m>50, 2^(2-m) < 2^-48 in our verification range.
        if m <= 50 and x*2**(m-2) <= 1:
            c, d, extra = 4, m, 1
        else:
            c, d, extra = 2, m-1, 0
        u, v = logarithm(c/x)
        q_lo, q_hi = exponential((u/d, v/d))
        B_lo = d*(q_lo-1)-extra
        B_hi = d*(q_hi-1)-extra
        left_lo = (d-1)*q_lo-d-extra
        left_hi = (d-1)*q_hi-d-extra
    low, high = power_b(x, p)
    rho = 1-1/p
    G_lo = x*B_lo-rho*(1-x)*(1-low)
    G_hi = x*B_hi-rho*(1-x)*(1-high)
    return (G_lo, G_hi, left_lo, left_hi,
            rho*(1-(p+1)*high), rho*(1-(p+1)*low))


def certify(dimension, low, high, witness):
    require(1 <= low < high <= 33, "power bracket")
    require(value_and_slopes(witness, high, dimension)[1] < 0,
            "upper exponent did not give a negative test")
    # Away from [2^-48,1/2] the elementary bounds in the note apply.
    @lru_cache(maxsize=None)
    def data(x):
        return value_and_slopes(x, low, dimension)

    stack = [(ONE/2**j, ONE/2**(j-1), 0) for j in range(2, 49)]
    leaves = 0
    while stack:
        a, b, depth = stack.pop()
        left, right = data(a), data(b)
        # First derivative part decreases; the second increases.
        slope_lo = right[2]+left[4]
        slope_hi = left[3]+right[5]
        if (slope_lo >= 0 and left[0] > 0) or (slope_hi <= 0 and right[0] > 0):
            leaves += 1
            continue
        middle = (a+b)/2
        error = max(abs(slope_lo), abs(slope_hi))*(b-a)/2
        if data(middle)[0] > error:
            leaves += 1
            continue
        require(depth < 60, "lower exponent not certified on full interval")
        stack.extend(((a, middle, depth+1), (middle, b, depth+1)))
    return leaves


def suspect(n):
    # No decision relies on these float computations.
    m = n-1

    def gap(p, a):
        if math.log(4/a) >= m*math.log(2):
            price = m*math.expm1(math.log(4/a)/m)-1
        else:
            price = (m-1)*math.expm1(math.log(2/a)/(m-1))
        return price+(1-1/p)*(1-a)*math.expm1(p*math.log1p(-a))/a

    lower, upper = 5., 33.
    for _ in range(57):
        p = (lower+upper)/2
        a, b = 0., .5
        for _ in range(74):
            u, v = a+(b-a)/3, b-(b-a)/3
            if gap(p, u) > gap(p, v):
                a = u
            else:
                b = v
        x = (a+b)/2
        if gap(p, x) > 0:
            lower = p
        else:
            upper = p
    midpoint = Q(round(p*10**12), 10**12)
    return midpoint-Q(1, 10**12), midpoint+Q(1, 10**12), Q(round(x*10**12), 10**12)


def interval(x):
    if isinstance(x, tuple):
        return x
    return Q(x), Q(x)


def mul(*args):
    lo = hi = ONE
    for term in args:
        a, b = interval(term)
        values = (a*lo, a*hi, b*lo, b*hi)
        lo, hi = min(values), max(values)
    return lo, hi


def add(*args):
    pairs = [interval(x) for x in args]
    return sum(a for a, _ in pairs), sum(b for _, b in pairs)


def inv(x):
    lo, hi = interval(x)
    require(0 < lo <= hi, "interval inverse")
    return 1/hi, 1/lo


def output(x, places=14):
    a, b = interval(x)
    require(0 < a <= b, "positive result expected")
    factor = 10**places

    def decimal(num):
        return f"{num//factor}.{num%factor:0{places}d}"
    return (decimal((factor*a)//1), decimal(ceiling(b.numerator*factor, b.denominator)))


def verify_limit():
    leaves = certify(None, P_LOW, P_HIGH, (A_LOW+A_HIGH)/2)
    print("p_rect", *output((P_LOW, P_HIGH), 16), "cover", leaves)
    # The shape argument proves there is only one interior minimum of G at contact.
    P = P_LOW, P_HIGH
    al = A_LOW, A_HIGH
    rho = add(1, mul(-1, inv(P)))

    def slope(x):
        bp = power_b(x, P_HIGH)[0], power_b(x, P_LOW)[1]
        return add(logarithm(2/x), -1, mul(rho, add(1, mul(-1, add(P, 1), bp))))
    require(slope(A_LOW)[1] < 0 < slope(A_HIGH)[0], "root bracket")
    print("alpha_rect", *output(al, 15))

    b = 1-A_HIGH, 1-A_LOW
    bp = power_b(A_HIGH, P_HIGH)[0], power_b(A_LOW, P_LOW)[1]
    log_b = logarithm(1/b[1])[0], logarithm(1/b[0])[1]  # -log b
    L = logarithm(2/A_HIGH)[0], logarithm(2/A_LOW)[1]
    # U = -G_p, J = G_ap, M = G_aa at contact.
    U = add(mul(b, add(1, mul(-1, bp)), inv(P), inv(P)), mul(rho, b, bp, log_b))
    J = add(mul(add(1, mul(-1, add(P, 1), bp)), inv(P), inv(P)),
            mul(-1, rho, bp, add(1, mul(-1, add(P, 1), log_b))))
    M = add(mul(-1, inv(al)), mul(add(mul(P, P), -1), bp, inv(b)))
    threshold_rate = mul(al, L, L, ONE/2, inv(U))
    a_rate = mul(-1, add(mul(J, threshold_rate), mul(L, add(L, -2), ONE/2)), inv(M))
    print("coefficient of 1/(n-2) in R_n:", *output(threshold_rate, 11))
    print("coefficient of 1/(n-2) in alpha_n:", *output(a_rate, 11))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dimensions", nargs="*", type=int,
                        default=[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 20, 50, 100, 1000])
    args = parser.parse_args()
    verify_limit()
    for n in args.dimensions:
        require(3 <= n <= 10**12, "supported dimension: 3 .. 10^12")
        low, high, witness = suspect(n)
        leaves = certify(n, low, high, witness)
        print("n", n, "R_n", *output((low, high), 12), "cover", leaves)
    print("PASS: rational interval checks for the rectangular-cycle mechanism only.")


if __name__ == "__main__":
    main()
