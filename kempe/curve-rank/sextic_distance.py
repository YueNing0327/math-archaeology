"""Exact rational checks and outward length brackets for sextic-distance.md.

All results refer to the static target at theta = 0, not a moving trajectory.
Python standard library.  Run: python -B kempe/curve-rank/sextic_distance.py
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt

if __package__:
    from .select_rank import multiply, project, rank, sym
else:
    from select_rank import multiply, project, rank, sym


def constants(p, q, u):
    R, b = p*p + q*q, q*q - p*p
    return R, 2*b-u*u, R*R-2*u*u*b, u*u*R*R


def matrix(B, C, D, x, y, c):
    return [[-D, 0, x, y], [0, C-2*x, -y, c],
            [x, -y, B-2*c, 0], [y, c, 0, 1]]


def eliminate(M, k):
    keep = [i for i in range(len(M)) if i != k]
    return [[M[i][j] - F(M[i][k]*M[k][j], M[k][k])
             for j in keep] for i in keep]


def check_schur(B, C, D, x, y, c):
    H = matrix(B, C, D, x, y, c)
    assert project(H) == [-D, 0, C, 0, B, 0, 1]
    Q = eliminate(H, 3)
    assert Q[0][0] < 0
    S = eliminate(Q, 0)
    a = C - 2*x - D*c*c/(D+y*y)
    b = -y*(1+x*c/(D+y*y))
    d = B - 2*c + x*x/(D+y*y)
    assert S == [[a, b], [b, d]]
    if a <= 0:
        assert 2*x+c*c >= C
    if d >= 0:
        assert 2*c-x*x/D <= B
    return H, a, d


def check_family():
    choices = (F(1, 4), F(1, 2), F(1), F(2), F(3))
    total = 0
    for p, q, u in product(choices, repeat=3):
        R, B, C, D = constants(p, q, u)
        for sign in (-1, 1):
            x, c = -u*R*(u+2*sign*p), R+2*sign*p*u
            H, a, d = check_schur(B, C, D, x, F(0), c)
            first = multiply([-u, 1], [R, -2*sign*p, 1])
            second = multiply([u, 1], [R, 2*sign*p, 1])
            assert H == sym(first, second) and rank(H) == 2 and a == d == 0
        for j in range(-7, 8):
            z = F(j, 8)
            c = R + 2*p*u*z
            x = (C - c*c)/2
            H, a, d = check_schur(B, C, D, x, F(0), c)
            assert rank(H) == 3 and a == 0 and d < 0
            if not j:
                assert d == -4*p*p*(1+u*u*q*q/(R*R))
            if (p, q, u) == (1, 2, 1):
                assert d == (c-3)*(c-7)*(c*c+10*c+41)/100
            y = F(2*j+1, 5)
            check_schur(B, C, D, x, y, c)
            x = -u*R*(u+2*p*z)
            c = (B+x*x/D)/2
            H, a, d = check_schur(B, C, D, x, F(0), c)
            assert rank(H) == 3 and a > 0 and d == 0
            if not j:
                assert a == 4*p*p*(q*q+u*u)
            if (p, q, u) == (1, 2, 1):
                assert a == -(x+15)*(x-5)*(x*x-10*x+425)/2500
                assert c == 3+2*z+2*z*z
                assert rank(matrix(B, C, D, x, 0, 5+2*z)) == 4
            check_schur(B, C, D, x, y, c)
            total += 1
    print(f"PASS: {len(choices)**3} parameter triples; {total} pairs of arc points,")
    print("      plus the two endpoints and off-plane Schur checks for every family.")


def sqrt_bounds(x, bits=112):
    """Enclose a rational square root in a dyadic interval using integer sqrt."""
    x = F(x)
    unit = 1 << bits
    low = isqrt(x.numerator * unit**2 // x.denominator)
    return F(low, unit), F(low+1, unit)


def log_base_bounds(y, n=24):
    """For 1 <= y <= 2, use 2*atanh((y-1)/(y+1)) and a geometric tail."""
    assert 1 <= y <= 2
    z = F(y-1, y+1)
    lower = sum(2*z**(2*j+1)/(2*j+1) for j in range(n))
    tail = 2*z**(2*n+1)/((2*n+1)*(1-z*z))
    return lower, lower+tail


def log_bounds(y):
    """Positive y >= 1; decrease by powers of two."""
    assert y >= 1
    m = 0
    while y > 2:
        y /= 2
        m += 1
    ll, lu = log_base_bounds(F(2))
    a, b = log_base_bounds(y)
    return a + m*ll, b + m*lu


def primitive(x):
    """Return rational enclosures of the integral of sqrt(1+t^2) from 0 to x."""
    x = F(x)
    if x < 0:
        lo, hi = primitive(-x)
        return -hi, -lo
    a, b = sqrt_bounds(1+x*x)
    return (x*a+log_bounds(x+a)[0])/2, (x*b+log_bounds(x+b)[1])/2


def length(start, end, scale):
    b0, b1 = primitive(end)
    a0, a1 = primitive(start)
    l, h = sqrt_bounds(6)
    assert 0 < b0-a1 < b1-a0
    return (b0-a1)*scale*l, (b1-a0)*scale*h


def lengths(p, q, u):
    R = p*p+q*q
    negative_branch = length(R-2*p*u, R+2*p*u, 1)
    positive_branch = length((1-2*p/u)/R, (1+2*p/u)/R, u*u*R*R)
    return negative_branch, positive_branch


def decimal_bounds(pair, places=12):
    def render(k):
        return f"{k // base}.{k % base:0{places}d}"
    base = 10**places
    a, b = pair
    assert 0 <= a <= b and b-a < F(1, base)
    return "[" + render((base*a)//1) + ", " + render(-((-base*b)//1)) + "]"


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_family()
    neg, pos = lengths(F(1), F(2), F(1))
    chord = sqrt_bounds(2496)
    assert chord[1] < neg[0] < neg[1] < pos[0]
    print("Chord (rank four inside):", decimal_bounds(chord))
    print("Optimal (two negatives): ", decimal_bounds(neg))
    print("Old path (two positives):", decimal_bounds(pos))
    print("Percent saved:           ", decimal_bounds(
        (100*(1-neg[1]/pos[0]), 100*(1-neg[0]/pos[1]))))
    # Pythagorean triples give rational values of sqrt(R), above and below 1.
    for a, b, c in ((3, 4, 5), (5, 12, 13)):
        for den in (c-2, c, c+2):
            p, q = F(a, den), F(b, den)
            for u in (F(1), F(c, den)):
                x, y = lengths(p, q, u)
                if c == den:
                    assert x == y
                elif (c > den) == (u == 1):
                    assert x[1] < y[0]
                else:
                    assert y[1] < x[0]
    print("PASS: branch reversal checks at u=1 and u=sqrt(R).")


if __name__ == "__main__":
    main()
