"""Rigorous checks of the tiny difference N_k/M_k - 1.  Integer arithmetic only.

See the last section of the accompanying proof, in particular the bound for
the half-mesh quadrature. Python 3.10+, no files or external packages needed.
"""
from math import isqrt


def check(ok):
    if not ok:
        raise ArithmeticError("interval check failed")


def atan_inverse(a, scale):
    """Bounds for scale * arctan(1/a), using an alternating series."""
    total = 0
    power = a
    j = 0
    while True:
        term = scale // ((2*j+1)*power)
        if not term:
            return total-j-1, total+j+1
        total += -term if j % 2 else term
        power *= a*a
        j += 1


def root_pi(scale):
    """Integer bounds on scale * sqrt(pi), via Machin's formula."""
    a, b = atan_inverse(5, scale)
    c, d = atan_inverse(239, scale)
    lo, hi = 16*a-4*d, 16*b-4*c
    check(8*lo > 25*scale and hi < 4*scale)
    return isqrt(lo*scale), 1+isqrt(hi*scale)


def half_mesh_error(k, factorial_k):
    """Return a rational bound for |N_k - (M_k + H_k)/2|."""
    # Rotate to z=(1+2i)x. Use exp(2)<9 and 8*pi-2>23.
    num = 18*factorial_k*5**((k+2)//2)*(12*k+23)
    den = 12*k*23**(k+1)
    return num, den


def intervals(k, scale, root_bounds):
    """A common denominator for lower/upper bounds on M_k and N_k-M_k."""
    check(k >= 3)
    end = max(64, k)
    # Integer mesh sum = m/f; half-offset sum = h/(g*sqrt(pi)).
    m, f = 0, 1
    h, g = 0, 2**k
    for i in range(end+1):
        if i:
            last_m = i**k
            m = i*m+last_m
            f *= i
        if i == k:
            factorial_k = f
        u = 2*i+1
        last_h = u**k << (i+1)
        h = u*h+last_h
        g *= u
    # After 'end' each ratio to the preceding term is < 1/2, on both meshes.
    a, b = root_bounds
    p, q = half_mesh_error(k, factorial_k)
    # Common denominator is 2*f*g*a*b*q.
    mbase = g*a*b*q
    hbase = f*scale*q
    err = p*f*g*a*b
    low_m, high_m = m*mbase, (m+last_m)*mbase
    low_gap = h*hbase*a - high_m - 2*err
    high_gap = (h+last_h)*hbase*b - low_m + 2*err
    check(low_gap < high_gap)
    return 2*low_m, 2*high_m, low_gap, high_gap


def mantissa(v):
    return f"{v//1000}.{v%1000:03d}"


def report(k, scale, root_bounds):
    a, b, c, d = intervals(k, scale, root_bounds)
    check(0 < a < b and c*d > 0)
    sign = "+" if c > 0 else "-"
    if d < 0:
        c, d = -d, -c
    # 10^-exponent is the place of the leading digit.
    exponent = max(0, ((b.bit_length()-c.bit_length())*30103)//100000)
    while c*10**exponent < b:
        exponent += 1
    while c*10**exponent >= 10*b:
        exponent -= 1
    power = 10**(exponent+3)
    v = c*power//b
    check(1000 <= v <= 9999 and v == d*power//a)
    print(f"k={k:4d}   {sign}  [{mantissa(v)}, {mantissa(v+1)}) x 10^-{exponent}")


if __name__ == "__main__":
    tests = (32, 64, 128, 256, 512, 1024, 2048, 4096)
    scale = 10**(max(tests)+64)
    bounds = root_pi(scale)
    print("Enclosures for N_k/M_k - 1 (sign followed by magnitude):")
    for k in tests:
        report(k, scale, bounds)
