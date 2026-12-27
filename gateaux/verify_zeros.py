"""Small zero disks for P(z) = sum_{n>=1} n**z / n!, n**z = exp(z log n).

Python 3 standard library. All certification inequalities use integers only.
Search seeds are approximate; neither they nor Newton convergence are trusted.
The target column is *illustrative*, not part of the certificates.
"""
from functools import lru_cache
from math import factorial, log, sqrt

SCALE = 10**76
RADIUS_DENOMINATOR = 10**28
HALVINGS = 23
# (nominal T, real and imaginary parts of a search seed times 10^6)
SEEDS = [
    (100, 11720159, 101253152),
    (500, 38834575, 498717741),
    (2000, 82645799, 2012307262),
    (10000, 226959809, 9975821540),
    (100000, 826714819, 99950511100),
]


def check(condition):
    if not condition:
        raise ArithmeticError("Certificate conditions not satisfied")


def twice_atanh(p, q):
    # 0 <= p/q <= 1/3. Lower bound in units 1/SCALE; <91 units lost:
    # 90 floors and a tail bounded by 2*(1/3)^181/(181*(1-1/9)).
    check(0 <= 3*p <= q and q > 0)
    return sum((2*SCALE * p**k) // (k * q**k) for k in range(1, 181, 2))


LOG_TWO = twice_atanh(1, 3)


@lru_cache(None)
def log_lower(n):
    # At most 11 copies of the preceding error, hence <1024 units.
    check(1 <= n <= 1024)
    k = n.bit_length() - 1
    return k*LOG_TWO + twice_atanh(n - 2**k, n + 2**k)


def complex_power(real_shift, imag, ell):
    """exp((real_shift + i imag)/SCALE * log n), ell=log_lower(n).

    Return scaled real and imaginary parts with complex error <= EXP_ERR units.
    """
    check(-SCALE <= real_shift <= 0 and abs(imag) <= 110000*SCALE)
    divisor = SCALE * 2**HALVINGS
    a, b = real_shift*ell // divisor, imag*ell // divisor
    # w=(a+ib)/SCALE approximates the halved exponent to <16 units:
    # 110001 * 1024 / 2^23 + 2 < 16. Both real parts are nonpositive,
    # so exp is 1-Lipschitz on the joining segment.
    check(2*(abs(a) + abs(b)) <= SCALE)
    # Horner: two floors per step, contraction <=1/2, total <4 units.
    # The degree-50 Taylor tail is <=2/(2^51*51!) <1 unit.
    u, v = SCALE, 0
    for k in range(50, 0, -1):
        u, v = (SCALE + (u*a - v*b)//(SCALE*k),
                (v*a + u*b)//(SCALE*k))
    # Start with <=21 units of error. True modulus <=1 at every step.
    # With error E<SCALE, one squaring and floors cost <=3E+2 units.
    for _ in range(HALVINGS):
        u, v = (u*u - v*v)//SCALE, (2*u*v)//SCALE
    return u, v


EXP_ERR = 22 * 3**HALVINGS - 1
check(EXP_ERR < SCALE)
check(18*SCALE < 8 * 181 * 3**181)
check(2*SCALE < 2**51 * factorial(51))
check(110001*1024 < 14 * 2**HALVINGS)


def evaluate(real, imag):
    """Scale by N!: P at extra scale SCALE, P' at extra scale SCALE^2."""
    m = real // SCALE + 1
    count = m + 96
    check(1 <= m and count <= 1024)
    # m dominates Re z everywhere on this closed disk.
    check((m*SCALE - real) * RADIUS_DENOMINATOR >= SCALE)
    multiplicity = 1  # N!/n!, updated downward
    total = value_r = value_i = derivative_r = derivative_i = 0
    for n in range(count, 0, -1):
        weight = multiplicity * n**m
        multiplicity *= n
        ell = log_lower(n)
        check(ell + 1024 < 8*SCALE)
        u, v = complex_power(real - m*SCALE, imag, ell)
        value_r += weight*u
        value_i += weight*v
        derivative_r += weight*u*ell
        derivative_i += weight*v*ell
        total += weight
    # Beyond N, P, P', P'' all have terms <= n^(m+2)/n!.
    # Ratio <= e^((m+2)/(N+1))/(N+2) <3/(N+2)<1/2.
    # Tail in N! units is <=2*(N+1)^(m+1).
    tail = 2 * (count+1)**(m+1)
    return value_r, value_i, derivative_r, derivative_i, total, tail


def refine(real, imag):
    # Just a search aid. The final center is rounded and re-evaluated.
    for _ in range(3):
        u, v, p, q, _, _ = evaluate(real, imag)
        norm = p*p + q*q
        real -= (u*p + v*q)*SCALE**2 // norm
        imag -= (v*p - u*q)*SCALE**2 // norm
    return real // 10**42 * 10**42, imag // 10**42 * 10**42


def fixed(number):
    return f"{number//SCALE}.{(number%SCALE)//10**42:034d}"


def certify(nominal, seed_real, seed_imag):
    real, imag = refine(seed_real*SCALE//10**6, seed_imag*SCALE//10**6)
    u, v, p, q, total, tail = evaluate(real, imag)
    # All three bounds in units of 1/(N! SCALE). The derivative uses
    # |log n|<8, error <1024/SCALE and true reduced exponential modulus <=1.
    upper = abs(u) + abs(v) + total*EXP_ERR + tail*SCALE
    lower = (max(abs(p), abs(q))//SCALE
             - total*(8*EXP_ERR + 1024) - tail*SCALE)
    second = (64*total + tail)*SCALE
    # Rouche against P'(c)*(z-c): |P(c)| + r^2 M2/2 < r |P'(c)|.
    d = RADIUS_DENOMINATOR
    lhs = 2*d*d*upper + second
    rhs = 2*d*lower
    check(0 < lhs < rhs)
    # Upper bound rounded UP in parts per billion.
    ppb = (10**9 * lhs + rhs - 1) // rhs
    check(ppb < 10**9)
    target = (3*sqrt(2)/(4*log(4)))*sqrt(nominal*log(nominal))
    print(f"{nominal:6}  {target:10.6f}  {fixed(real)} + {fixed(imag)}i"
          f"  {real//SCALE+97:4d}  {ppb}/10^9")


if __name__ == "__main__":
    print("P(z) = sum_{n>=1} n^z / n!. Radius r=10^-28.")
    print("T       target_Re   certified disk center c"
          "                                            N    ratio <=")
    for seed in SEEDS:
        certify(*seed)
    print("ratio = (|P(c)| + r^2 sup_disk |P''|/2) / (r |P'(c)|).")
    print("Each disk contains precisely one zero, counted with multiplicity.")
    print("T and target_Re are reference values only; no asymptotic claim.")
