"""Directed scalar checks for comb-bound.md and infinite-choice.md.

Python 3.11+, standard library; keep verify_winding.py alongside this file.
These are not PDE simulations. They do not locate an exact geometric zero.
"""
from fractions import Fraction as Q
from math import factorial
from verify_winding import LOG2, log_bounds, require


def exponential_box():
    # L>=256m. m<=L. Replace growing powers of m by powers of L, then
    # use alpha<L^-10, beta<L^-11, r<L^-21. Worst case is at L=256.
    L = Q(256)
    a, b, r = L**-10, L**-11, L**-21
    require(Q(21, 2)*log_bounds(L).hi < L/4 and 42 < L, "alpha decay")
    require(2*L*a+4*r < Q(".01") and 8*L*b < Q(".01"), "layout")
    require(2*L*a + 3*r < Q(".5"), "base Taylor variable")
    # 2/L*(3*r+(2*m*alpha+3*r)^2) <= 24*m^2*r.
    require(6/L + 2*(2+3*b)**2 < 24, "base Taylor coefficient")
    require(4*5/(1-5*L*b) < 40, "dipole remainder")
    require(24+40/L <= 200 and 8+200*L*a < 13, "boundary values")
    require(1600*8*L**5*a < 1, "balance faces")
    require(13/(Q(1, 2)-LOG2.hi/L) < 39 and 8*L*b < Q(1, 2), "flux")
    require(52*L**2*b < Q(".01") and
            Q(99, 101) > Q(".9") and Q(101, 99) < Q("1.1"), "winding faces")
    require(Q(39, 4)/Q(".99") < 11 and 11*L**2*a < Q(".01"), "Ec")
    # Uniform for L>=256: compare ratios after dividing by L.
    require((Q(".5")+Q(".02")/L)/(Q(".5")-LOG2.hi/L) < Q("1.5"), "periods")
    require(12*L*b < Q(1, 3) and 2*r < Q(1, 3), "Fourier ratio")
    require(Q("1.01")/(1-Q("1.01")*r)+1/(Q(".99")-r) < 5 and
            4/(1-4*L*b) < 8, "geometric sums")
    require(2*L*a+3*L*(5*r+8*L**2*b) < Q(".01"), "regular parts")
    require(log_bounds(Q(4, 3)).lo > Q(".02"), "negative S coefficient")
    require(-L/4+Q(".01")+log_bounds(3).hi+Q(3, 2)*log_bounds(L).hi < 0 and
            Q(3, 2)/L < Q(1, 4), "negative q^2 coefficient")
    print("PASS: scalar envelopes for all L >= 256 m.")


def example(N):
    """Enclose sigma_j by the full Miranda box, not an individual zero."""
    m = len(N)
    L = 256*m
    require(all(isinstance(n, int) and n >= L+1 for n in N), "targets")
    print(f"m={m}, L={L}, log radius=-{L}")
    for j, n in enumerate(N, 1):
        v = Q(2*n-1, 2)
        lo, hi = L/(8*v), L/(2*v)
        require(0 < lo <= hi <= Q(1, 2), "sigma range")
        require(Q(".9")*L/(4*lo) > v > Q("1.1")*L/(4*hi), "opposite signs")
        print(f"  pair {j}: windings ({1-n},{n}); sigma in [{lo},{hi}]")


def infinite_bounds():
    # Bound exp(2) by its first 15 terms plus the geometric tail.
    s = sum(Q(2**j, factorial(j)) for j in range(15))
    upper = s + Q(2**15, factorial(15))/(1-Q(2, 16))
    require((upper+1/s)/2 < 4 and upper/4 < 2, "cosh(2), sinh(2)/2")
    d = Q(1, 4)  # max of delta_n and n*delta_n
    require(5*d/1000 < Q(1, 4) and 4*d/1000 < Q(1, 8), "local disks")
    far = Q(32, 1000)/3
    earlier = Q(4, 1000)/Q(11, 16)**2
    require(earlier < Q(".009") and far < Q(".011"), "cross influences")
    require(earlier+far < Q(".020"), "sum")
    require(Q(".020")+Q(5, 16) < 1 and
            Q(1, 2)+(Q(".020")+Q(5, 16))*d < 1 and far+Q(1, 2) < 1,
            "period-preserving perturbations")
    print("PASS: infinite-domain tail bounds; the lower bound uses a harmonic limit.")


if __name__ == "__main__":
    exponential_box()
    example((10**3, 10**6, 10**12))
    infinite_bounds()
