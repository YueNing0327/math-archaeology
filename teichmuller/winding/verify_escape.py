"""Directed rational checks for escape.md. Python >=3.11, standard library.

The bounds on the true optimum use the analytic estimates in escape.md;
we never sample the punctured domain or subtract close floating point numbers.
"""
from fractions import Fraction as Q
from math import factorial
from verify_winding import PI, Interval, log_bounds, require, show


def constants():
    # Sum the first 13 terms of exp(8), a strict lower bound.
    require(sum(Q(8**n, factorial(n)) for n in range(13)) > 2000, "rho")
    r = Q(1, 2000)
    require(4/(PI.lo*(1-2*r)) < Q("1.28"), "Fourier coefficients")
    far = 1/(1-r**4)+1/(1-r**3-r**4)
    require(Q("1.28")*far < Q("2.6"), "isolated circle")
    require(Q("1.28")*(r**3*far+1/(1-r)) < 3, "close circles")
    require(Q(9, 16)*far < 2 and Q(9, 8)/8 < Q(1, 4), "model oscillation")
    # K+1 <= Q/4+1/2 <= 5Q/16; Delta <= 2 rho^3.
    require(2*Q(5, 16)*r**2/8 < Q(1, 4), "close pair slack")
    require(32/(32-log_bounds(2).hi) < Q("1.1"), "collar slopes")
    require(Q(3, 4)-Q(1, 16)-r**3/128 > Q(".68") and
            Q(1, 2)+3*r/4 < Q(".501"), "excluded windings")
    require(Q("2.6")/4+Q(2, 8) == Q(".9"), "positive strict gap")


def bracket(L, t):
    """For inputs known to satisfy (1), use eta <= 1/t."""
    mu = Q(L)/(4*t)-Q(1, 2)
    return (mu-Q(1, t))//1, (mu+Q(1, t))//1


def prescribed(n):
    require(n >= 2, "N")
    L, t = 16*n*n, 4*n
    # exp(t) > 1+t+t^2/2+t^3/6, already sufficient here.
    require(8 <= t and 8*t <= L < 1+t+Q(t*t, 2)+Q(t**3, 6), "geometry")
    lo, hi = bracket(L, t)
    require(lo == hi == n-1, "prescribed pair")
    print(f"N={n} L={L} t={t}: {(0,-lo,lo+1)} / {(1,lo+1,-lo)}")


def continuous(L):
    # t=ln(L), d=L*eps: eta=1/t, monotone endpoints.
    t = log_bounds(L)
    require(t.lo >= 8 and 8*t.hi <= L, "continuous geometry")
    lo = (Q(L-4, 4)/t.hi-Q(1, 2))//1
    hi = (Q(L+4, 4)/t.lo-Q(1, 2))//1
    require(1 <= lo <= hi <= lo+1, "consecutive integers")
    print(f"d=L*eps, L={L}: {lo} <= m <= {hi}")


def exp_neg(n):
    # Tail after n^180/180! is at most the next term times a geometric sum.
    require(0 < n <= 32, "exp argument")
    s = sum(Q(n**k, factorial(k)) for k in range(181))
    tail = Q(n**181, factorial(181))/(1-Q(n, 182))
    return Interval(1/(s+tail), 1/s)


def second_place():
    # L=64, t=8. R=e^-32, s0=e^-24. s0 <= Delta <= s0/(1-s0).
    R, s = exp_neg(32), exp_neg(24)
    delta = Interval(s.lo, s.hi/(1-s.hi))
    m, upper = bracket(64, 8)
    require(m == upper == 1, "N=2")
    ref = 32-(Q(2*m+1, 2)*delta.hi)
    err = Interval((ref-Q(".65")*64*R.hi)/2,
                   (32-Q(2*m+1, 2)*delta.lo+16*R.hi)/2)
    gap = delta.widen((Q(".65")*64+16)*R.hi)/2
    require(0 < gap.lo and err.hi < 16, "true advantage")
    print("N=2, E_*", show(err, 15))
    print("N=2, E_next - E_*", show(gap, 16))


if __name__ == "__main__":
    constants()
    for n in (2, 3, 10, 100, 10**6):
        prescribed(n)
    for L in (10**4, 10**6, 10**12):
        continuous(L)
    second_place()
    print("PASS: scalar bounds, integer choices and the positive gap in escape.md.")
