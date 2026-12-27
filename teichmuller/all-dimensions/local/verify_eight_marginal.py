"""Exact Bernstein certificate for eight-marginal.md; standard library only."""
import argparse
from fractions import Fraction as Q
from math import comb

from verify_nine_marginal import add_scaled, bernstein, multiply, split


D, C_MAX = Q(1, 6), Q(".6932")
L = 1+C_MAX+D
M, KAPPA, LAMBDA = Q(".613"), Q(".10"), Q("4.12")
MU = Q(".259")


def gap_polynomial():
    z = [Q(0)]+[Q(1, i) for i in range(1, 7)]
    t = [a*KAPPA/LAMBDA for a in z]
    t[1] += (L-1)*KAPPA/LAMBDA
    assert min(t) >= 0 and sum(t) < Q(2, 3)
    # E(t) = t*(1+t*(1/2+t/5))
    inner = [Q(1, 2)]
    add_scaled(inner, Q(1, 5), t)
    outer = [Q(1)]
    add_scaled(outer, 1, multiply(t, inner))
    beta = [M]
    add_scaled(beta, M-1/KAPPA, multiply(t, outer))
    gap = z.copy()
    gap[0] += MU-L*M
    add_scaled(gap, 1, multiply([L, 1-2*L, L-1], beta))
    assert len(gap) == 21
    return gap


def check_identity(row):
    # The two polynomials of degree at most 20 agree at 21 rational points.
    for j in range(21):
        w = Q(j, 20)
        r = 1-w
        z = sum(w**i/i for i in range(1, 7))
        t = (z+(L-1)*w)*KAPPA/LAMBDA
        e = t+t**2/2+t**3/5
        upper = L*M-z-r*(1+r*(L-1))*(M-(1/KAPPA-M)*e)
        value = sum(comb(20, i)*w**i*r**(20-i)*b for i, b in enumerate(row))
        assert upper+value == MU


def certify(refine):
    x = Q(1, 3)
    low = 2*sum(x**(2*j+1)/(2*j+1) for j in range(5))
    assert 0 < D < low and low+2*x**11/(11*(1-x*x)) < C_MAX < 1
    assert 0 < M < 1/KAPPA and 0 < KAPPA*L < LAMBDA and L < LAMBDA
    row = bernstein(gap_polynomial())
    check_identity(row)
    rows = [row]
    for _ in range(6+refine):
        rows = [half for row in rows for half in split(row)]
    minimum = min(min(row) for row in rows)
    assert minimum > 0
    print("Bernstein: degree 20 on", len(rows), "closed intervals")
    print("Certified minimum of mu minus polynomial upper bound, x1e-12:",
          minimum*10**12//1)
    print("PASS: every nested pair has marginal drop <", MU)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O or PYTHONOPTIMIZE.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=range(3), default=0)
    certify(parser.parse_args().refine)
