"""Certified brackets for the alternating two-level span threshold (stdlib).

    python -B kempe/span.py
    python -B kempe/span.py 6 12 32 --digits 16

For each N, prove W>0 at the lower span for ALL admissible s by dyadic
Bernstein subdivision. At the upper span give a rational witness W<0.
The mathematical link from W to order recovery is proved in span.md.
"""
import argparse
from fractions import Fraction as Q
from math import comb, lcm


def W(n, h, s):
    """Original expression, evaluated at rational h and s."""
    h, s = Q(h), Q(s)
    p = n-4
    u, v = (h-s)/(h+s), (s-1)/(s+1)
    return 1-u*(1-v**(p+1))/(1-v)+u*u*v**p


def power_coefficients(n, h):
    """Clear denominators with q=(h-1)/(h+1)=a/b, u=(a-bv)/(b-av).

    F=(b-av)^2 -(a-bv)(b-av)(1+...+v^p) +(a-bv)^2 v^p.
    On [0,q] F and W have the same sign. For q<=v<=1, F>0 trivially,
    so checking all of [0,1] neither loses nor adds possible failures.
    """
    h = Q(h)
    q = (h-1)/(h+1)
    a, b = q.numerator, q.denominator
    p = n-4
    f = [0]*(p+3)
    f[:3] = [b*b, -2*a*b, a*a]
    for j in range(p+1):
        f[j] -= a*b
        f[j+1] += a*a+b*b
        f[j+2] -= a*b
    f[p] += a*a
    f[p+1] -= 2*a*b
    f[p+2] += b*b
    assert f == f[::-1]
    return f


def bernstein(f):
    """Degree d Bernstein coefficients on [0,1], times a common positive integer."""
    d = len(f)-1
    choose = [comb(d, j) for j in range(d+1)]
    factor = lcm(*choose)
    terms = [a*(factor//c) for a, c in zip(f, choose)]
    return [sum(comb(i, j)*terms[j] for j in range(i+1)) for i in range(d+1)]


def halve(row):
    """de Casteljau at 1/2, clearing 2^d on BOTH children."""
    left, right = [], []
    for k in reversed(range(len(row))):
        left.append(row[0] << k)
        right.append(row[-1] << k)
        row = [a+b for a, b in zip(row, row[1:])]
    return left, right[::-1]


def certify(n, h, depth_limit=128):
    """Return (None, leaf count) for strict positivity, else (witness s, 0).

    Every accepted leaf has nonnegative Bernstein coefficients and strictly
    positive endpoints. All arithmetic in the subdivision is integer. An
    undecided span (e.g. an exact tangency) never counts as positive.
    """
    h = Q(h)
    if n < 6 or h <= 1:
        raise ValueError("need N >= 6 and span > 1")
    pending = [(bernstein(power_coefficients(n, h)), 0, 0)]
    leaves = 0
    while pending:
        coeffs, i, depth = pending.pop()
        if min(coeffs) >= 0 and coeffs[0] > 0 and coeffs[-1] > 0:
            leaves += 1
            continue
        if depth >= depth_limit:
            raise ArithmeticError(f"unresolved span {h}; possible tangency")
        left, right = halve(coeffs)
        if left[-1] < 0:
            v = Q(2*i+1, 1 << (depth+1))
            s = (1+v)/(1-v)
            # Check against the original, uncleared W independently.
            if not (1 < s < h and W(n, h, s) < 0):
                raise ArithmeticError("invalid negative witness")
            return s, 0
        pending.extend(((right, 2*i+1, depth+1), (left, 2*i, depth+1)))
    return None, leaves


def bracket(n, digits):
    """Bisection on the decimal grid, retaining strict certificates at both ends."""
    scale = 10**digits
    low, high = 9*scale, 13*scale
    witness, leaves = certify(n, Q(low, scale))
    upper_s, _ = certify(n, Q(high, scale))
    if witness is not None or upper_s is None:
        raise ArithmeticError("failed to enclose threshold")
    while high-low > 1:
        mid = (low+high)//2
        s, count = certify(n, Q(mid, scale))
        if s is None:
            low, leaves = mid, count
        else:
            high, upper_s = mid, s
    return Q(low, scale), Q(high, scale), leaves, upper_s


def decimal(x, digits):
    """Format an exact nonnegative grid value without conversion to float."""
    y = x*10**digits
    assert y.denominator == 1
    r, t = divmod(y.numerator, 10**digits)
    return f"{r}.{t:0{digits}d}"


def check_conversion(n, h):
    """Direct checks of clearing, power conversion and both dyadic children."""
    q = (h-1)/(h+1)
    f = power_coefficients(n, h)
    d = len(f)-1
    row = bernstein(f)
    left, right = halve(row)
    factor = lcm(*(comb(d, j) for j in range(d+1)))

    def evaluate(coeffs, v):
        return sum(c*comb(d, j)*v**j*(1-v)**(d-j) for j, c in enumerate(coeffs))

    for v in (Q(1, 4), Q(2, 5), Q(1, 2), Q(5, 6)):
        s = (1+v)/(1-v)
        value = W(n, h, s)*(q.denominator-q.numerator*v)**2
        assert value == sum(c*v**j for j, c in enumerate(f))
        assert factor*value == evaluate(row, v)
        child, x = (left, 2*v) if v <= Q(1, 2) else (right, 2*v-1)
        assert (1 << d)*factor*value == evaluate(child, x)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("N", nargs="*", type=int, default=[6, 7, 8, 9, 10, 12, 16, 20, 32])
    parser.add_argument("--digits", type=int, default=14, help="decimal places for both bounds")
    args = parser.parse_args()
    if not __debug__ or min(args.N) < 6 or args.digits < 1:
        parser.error("require assertions enabled, N>=6 and --digits>=1")
    print("N  strict lower bound    strict upper bound    positive leaves   upper witness s")
    for n in args.N:
        low, high, leaves, s = bracket(n, args.digits)
        check_conversion(n, low)
        assert certify(n, low) == (None, leaves) and W(n, high, s) < 0
        if n == 6:  # h_6 = 6 + 3 sqrt(5)
            assert (low-6)**2 < 45 < (high-6)**2
        print(f"{n:2}  {decimal(low, args.digits)}  {decimal(high, args.digits)}"
              f"  {leaves:4}   {s}")


if __name__ == "__main__":
    main()
