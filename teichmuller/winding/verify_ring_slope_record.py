"""Check the mod-7 depth record at small weights, with all symbolic jets.

No extrapolation from these tests: the all-depth statement is proved in
ring-slope-record.md. No external modules beyond the local project.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, prod

import verify_ring_edge_depth_finite as cuts
import verify_ring_edge_jets as jets
from verify_ring_edge_depth_finite import require


def residue(q):
    return q.numerator*pow(q.denominator, -1, 7) % 7


def series_check():
    # Check formulas from the original ratios rather than truncating first.
    h = v = Q(1)
    for l in range(72):
        if l:
            k = 3*l
            h *= Q((2*k-5)*(2*k-3)*(2*k-1), 24*l)
            v *= Q(2*k*(k-1)*(k-2), 2*k+1)
        require(h == Q(factorial(6*l), 192**l*factorial(3*l)*factorial(l)), l)
        s = h
        for i in range(102):
            # Using (1-t)^3 (1-t^7)^(-1/2) when l=0 and
            # (1-t^7)^(-1/2) when l=1.
            k, r = divmod(i, 7)
            low = ((-1)**r*comb(3, r) if not l else 5*int(not r) if l == 1 else 0)
            require(residue(s) == residue(low*Q(comb(2*k, k), 4**k)), ("S", l, i))
            s *= (3*l+Q(1, 2)+i)/(i+1)
            factor = {1: 5, 2: 4}.get(l, 0)
            require(residue(7*v*comb(3*l+i, i)) == factor*comb(3*l+i, i) % 7,
                    ("J", l, i))
    print("PASS: S and 7J coefficients through index 101, order 71.")


# Vectors encode polynomials in x=1+5z over F_7, without truncation.
def add(*rows):
    out = [0]*max(map(len, rows))
    for row in rows:
        for i, c in enumerate(row):
            out[i] = (out[i]+c) % 7
    while out and not out[-1]:
        out.pop()
    return tuple(out)


def times(*rows):
    out = (1,)
    for row in rows:
        acc = [0]*(len(row)+len(out))
        for i, a in enumerate(out):
            for j, b in enumerate(row):
                acc[i+j] += a*b
        out = add(acc)
    return out


def shift(row, n):
    return add((0,)*n+tuple(row))


def at_one(row):
    return sum(row) % 7


def test_detector(weight, table, scale):
    @lru_cache(None)
    def read(word):
        return Q(table[cuts.bits(cuts.span.encode(word))], scale)

    # Every monomial of the integral vs. every monomial of the end point,
    # allowing divergent words only in the second computation.
    polynomials = jets.generate(weight, reader=read, check_primitive=True)
    z = (4, 3)  # z=(x-1)/5
    s = [None]*(weight+3)
    for i in range(len(s)):
        constant = Q(comb(2*i, i), 4**i)
        slope = 5*prod((Q(7, 2)+j)/(j+1) for j in range(i))
        s[i] = add((residue(constant),), times((residue(slope),), z))
    require([s[j] for j in (0, 1, 3)] == [(0, 1), (4,), (6,)], "small S")
    xs = [()] + [shift(s[j], j-1) for j in range(1, len(s))]
    f, *g = [add(*(times((residue(c),), *(xs[j] for j in monomial))
                    for monomial, c in poly.items()))
             for poly in polynomials]
    require(len(f) <= weight and f[:2] == (0, 0), ("degree and root", f))
    if weight == 12:
        cubic = Q(691, 12)
    else:
        m = (weight-5)//3
        cubic = -Q(2**m, 4)*(7*m+22)
    require(polynomials[0][(1,)*(weight-4)+(3,)] == cubic, "symbolic cubic")
    require(f[2] == residue(-4**(weight-4)*cubic) != 0, "quadratic coefficient")
    print("PASS: weight", weight, "endpoint, cubic, F in x:", f)
    if weight != 12:
        return
    j = [add(times((5*comb(i+3, i),), z), times((4*comb(i+6, i),), z, z))
         for i in range(weight+3)]
    ra = add(*(shift(times((4,), s[u+3], row), u+2) for u, row in enumerate(g)),
             shift(times((-residue(Q(3, 4)),), f, s[1]), 1))
    require(j[1] == times((6,), z), "J1 derivative simplification")
    rb = add(*(shift(times(j[u+3], row), u+2) for u, row in enumerate(g)),
             shift(times((-5,), f, j[1]), 1))
    require(len(ra) <= weight+2 and ra[:3] == (0, 0, 5), ("a", ra))
    require(len(rb) <= weight+3 and rb[:3] == (0, 0, 4), ("b", rb))
    c, a, _ = cuts.EXPECTED[12]
    require(at_one(f) == residue(c), "leading C")
    require(at_one(ra)*residue(-2*Q(2, 3)**weight) % 7 == residue(a), "leading a")
    require(at_one(rb) == 0, "leading 7R_b")
    print("PASS: R_a and 7R_b in x:", ra, rb)


if __name__ == "__main__":
    series_check()
    little = cuts.lifted(3)
    first = cuts.small_bracket(5, 3)
    test_detector(8, first, 18)
    second = [a-b for a, b in zip(cuts.insert(first, little, 8, 3),
                                  cuts.insert(little, first, 3, 8))]
    test_detector(11, second, 18)
    test_detector(12, cuts.delta(), 288)
