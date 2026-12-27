"""Rational Bernstein proof for nine-marginal.md. No external packages."""
import argparse
from fractions import Fraction as Q
from math import comb


D = Q(1, 6)
C_MAX = Q(".6932")
M = Q(".506")
KAPPA = Q(".25")
LAMBDA = Q("4.8")
MU = Q(".146")
L = 1+C_MAX+D


def multiply(a, b):
    out = [Q(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def add_scaled(dest, factor, poly):
    dest.extend([Q(0)]*(len(poly)-len(dest)))
    for j, value in enumerate(poly):
        dest[j] += factor*value


def gap_polynomial():
    # Ascending powers of w=1-r. Replace z by its degree-four lower bound.
    z = [Q(0)]+[Q(1, i) for i in range(1, 5)]
    t = [a*KAPPA/LAMBDA for a in z]
    t[1] += (L-1)*KAPPA/LAMBDA
    assert all(x >= 0 for x in t) and sum(t) <= Q(2, 3)
    e = t.copy()
    t2 = multiply(t, t)
    add_scaled(e, Q(1, 2), t2)
    add_scaled(e, Q(1, 5), multiply(t, t2))
    m = [M]
    add_scaled(m, M-1/KAPPA, e)
    ry = multiply([1, -1], [L, 1-L])
    gap = [MU-L*M]
    add_scaled(gap, 1, z)
    add_scaled(gap, 1, multiply(ry, m))
    assert len(gap) == 15
    return gap


def bernstein(poly):
    degree = len(poly)-1
    return [sum(poly[i]*Q(comb(j, i), comb(degree, i)) for i in range(j+1))
            for j in range(degree+1)]


def split(row):
    # de Casteljau at 1/2 gives the two exact Bernstein control polygons.
    left, right = [row[0]], [row[-1]]
    while len(row) > 1:
        row = [(x+y)/2 for x, y in zip(row, row[1:])]
        left.append(row[0])
        right.append(row[-1])
    return left, right[::-1]


def certify(refine):
    # log 2 = 2 atanh(1/3): five positive terms plus a geometric tail.
    x = Q(1, 3)
    low = 2*sum(x**(2*j+1)/(2*j+1) for j in range(5))
    assert 0 < D < low and low+2*x**11/(11*(1-x*x)) < C_MAX < 1
    assert 0 < M < 1/KAPPA and 0 < KAPPA*L < LAMBDA and L < LAMBDA
    poly = gap_polynomial()
    rows = [bernstein(poly)]
    for _ in range(6+refine):
        rows = [half for row in rows for half in split(row)]
    minimum = min(min(row) for row in rows)
    assert minimum > 0
    print("Bernstein: degree", len(poly)-1, "on", len(rows), "closed intervals")
    print("Certified minimum of mu minus polynomial upper bound, x1e-12:",
          minimum*10**12//1)
    print("PASS: every nested pair has marginal drop <", MU)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O or PYTHONOPTIMIZE.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=range(3), default=0)
    certify(parser.parse_args().refine)
