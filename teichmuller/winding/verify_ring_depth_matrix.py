"""Check the 3-by-3 certificate in ring-depth-matrix.md.

All calculations are over Q[v]/(v^2); store a matrix as a pair of
rational matrices. The all-length result uses the proved recursion, not
extrapolation from the independent finite checks at the end.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb

from verify_ring_edge_motivic import primitive, cuts, require


def constant(*entries):
    require(len(entries) == 9, "matrix size")
    return tuple(Q(v) for v in entries)


zero = (Q(0),)*9
identity = constant(1, 0, 0, 0, 1, 0, 0, 0, 1), zero
a = constant(1, 1, 0, 0, 1, 0, 0, 0, 0), constant(0, 0, 0, 0, -1, 0, 0, 0, 0)
b = constant(0, 0, 0, -1, -2, -1, 0, 0, 0), constant(0, 0, 0, -1, 0, 0, 0, 0, 0)


def add(y, z):
    return tuple(tuple(r+s for r, s in zip(m, n)) for m, n in zip(y, z))


def scale(y, c):
    return tuple(tuple(c*t for t in row) for row in y)


def mul(y, z):
    def plain(m, n):
        return tuple(sum(m[i+u]*n[3*u+j] for u in range(3))
                     for i in (0, 3, 6) for j in range(3))
    return (plain(y[0], z[0]),
            tuple(r+s for r, s in zip(plain(y[1], z[0]), plain(y[0], z[1]))))


def comm(y, z):
    return add(mul(y, z), scale(mul(z, y), -1))


def entry(m):
    return m[0][2], m[1][2]


def letter_sum(n):
    out = zero, zero
    for digits in product("01", repeat=n):
        w = "".join(digits)
        v = primitive(w[::-1])
        require(v == primitive(w), "reversal", w)
        matrix = identity
        for letter in digits:
            matrix = mul(matrix, a if letter == "0" else b)
        out = add(out, scale(matrix, v))
    return out


def check_matrices():
    small = []
    for n, g, h, last in [(3, 0, 2, (4, -1)), (5, 4, 6, (19, -10))]:
        field = letter_sum(n)
        k = (constant(2+g, 2, 0, 0, 2+g, 0, 0, 0, h),
             constant(1, 0, 0, 0, -1, 0, 0, 0, -1))
        m = add(field, scale(k, -1))
        require(comm(a, k) == comm(b, m) == (zero, zero), "inner", n)
        require(entry(m) == last, "corner", n, m)
        for u in range(2):
            for j in (0, 1, 3, 4):
                require(m[u][j] == h*b[u][j], "top block")
        small.append((m, k))
    (m3, k3), (m5, k5) = small
    require(comm(k3, k5) == (zero, zero), "right multipliers")
    top = comm(m3, m5)
    for m in range(1, 17):
        require(all(not row[j] for row in top for j in (0, 1, 3, 4, 6, 7, 8)),
                "column support", m)
        require(entry(top) == (14*2**(m-1), -(7*m+22)*2**(m-1)), "iteration", m)
        top = comm(m3, top)
    print("PASS: 40 short words, generator identities, and 16 commutators.")


@lru_cache(None)
def all_threes(s):
    if len(s) == 3:
        return primitive(s)
    return sum((v*all_threes(t) for t, v in cuts(s, 3)), Q(0))


@lru_cache(None)
def threes_and_five(s, before):
    if len(s) == 5:
        require(before == 0, "number of cuts")
        return primitive(s)
    if before:
        return sum((v*threes_and_five(t, before-1)
                    for t, v in cuts(s, 3)), Q(0))
    return sum((v*all_threes(t) for t, v in cuts(s, 5)), Q(0))


def independent(m):
    # D_m = sum (-1)^k binom(m,k) partial_3^k partial_5 partial_3^(m-k).
    n = 3*m+5
    total, derivative = Q(0), Q(0)
    for middle in product("01", repeat=n-2):
        s = "1"+"".join(middle)+"0"  # chronological orientation
        score = (-1)**s.count("1")*sum((-1)**j*comb(m, j)*threes_and_five(s, m-j)
                                      for j in range(m+1))
        if not score:
            continue
        word = [1+len(t) for t in s.split("1")[1:]][::-1]
        r = word[0]-1
        g, dg = r, -r*(r-1)//2
        for k in word[1:]:
            g, dg = g*(k+1), dg*(k+1)-g*(k*(k-1)//2)
        total += score*g
        derivative += score*dg
    require((total, derivative) == (14*2**(m-1), -(7*m+22)*2**(m-1)),
            "literal word check", m, total, derivative)
    print("weight", n, ":", 2**(n-2), "words;", total, derivative)


if __name__ == "__main__":
    check_matrices()
    for index in (1, 2, 3):
        independent(index)
