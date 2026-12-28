"""Ordered endpoint count for the fixed Airy word coefficients."""
from fractions import Fraction as Q
from collections import defaultdict
from functools import lru_cache
from math import comb, factorial, prod

from verify_ring_clock_airy import column
from verify_ring_edge_depth_finite import Transfer, require


def words(n, alphabet):
    if n == 0:
        yield ()
    for k in alphabet:
        if k <= n and n-k != 1:
            for tail in words(n-k, alphabet):
                yield (k,)+tail


def read(v):
    n = len(v)
    return Q(sum((-1)**j*(1 << (n-j))*x for j, x in enumerate(v)), 3*16**n)


def apply(base, word, v=()):
    for k in reversed(word):
        v = base.backward(0, len(v), k, v)
    return v


def recovery():
    base = Transfer(13)
    for alphabet, start in ((range(1, 14), 1), (range(2, 14), 2), ((2, 3), 3)):

        def normal(w):
            if not w:
                return ()
            if start == 3:
                return tuple(sorted(w, reverse=True))
            rest = (start,)*(len(w)-1)
            return (sum(w)-sum(rest),)+rest

        @lru_cache(None)
        def recover(w, segments):
            if segments == 1:
                return apply(base, normal(w[:-1])+w[-1:])
            result = [0]*sum(w)
            for j in range(2, len(w)):
                if w[j-1] == 1:
                    continue
                left = normal(w[:j-1])+w[j-1:j]
                right = normal(w[:j])
                if left == right:
                    continue
                v = recover(w[j:], segments-1)
                if any(v):
                    for i, (x, y) in enumerate(zip(apply(base, left, v), apply(base, right, v))):
                        result[i] += x-y
            return tuple(result)

        count = 0
        for n in range(2, 14):
            limit = (n+3)//4 if start == 1 else (n-2)//5+1
            output = False
            for w in words(n, alphabet):
                count += 1
                expected = apply(base, w)
                output |= read(expected) != 0
                pieces = [recover(w, k) for k in range(1, 2+len(w)//2)]
                require(not any(any(v) for v in pieces[limit:]), ("truncation", w))
                require(tuple(map(sum, zip(*pieces[:limit]))) == expected, ("reconstruction", w))
            require(output, ("nonzero", n))
        recover.cache_clear()
        print("PASS: normalized segment expansion through weight 13, alphabet", start, "words", count)


def difference(base, i, j, v):
    return tuple(a-b for a, b in zip(apply(base, (i, j), v), apply(base, (j, i), v)))


def check_swaps():
    base = Transfer(48)
    for r in range(1, 11):
        v = base.source(0, r+1)
        for _ in range(r):
            v = difference(base, 1, 2, v)
        for a in range(4):
            expected = factorial(r)*Q(45, 64)**r*Q(3, 2)**a*prod(range(4*r, 4*r+a))
            require(read(apply(base, (1,)*a, v)) == expected, ("1,2 swap", r, a))
    print("PASS: exact 1,2 mixed differences, orders 1 through 10, all four residues.")


def scaled(h, j):
    m = h-j
    return (-225*j*(j-1),
            -2*j*(810*m*(m+1)+3240*m+2825),
            2*(-720*m*(m+1)-1620*m+1080*j*(m+2)),
            960*m-1440*j)


def endpoint_tests():
    base = Transfer(48)
    for k, g, scale in ((2, [0, -1], 1), (3, [-5, 0, 48], 48)):
        v = base.source(0, k)
        for r in range(501):
            value = 0
            for x in g:
                value = -4*value+x
            require(value != 0, ("integer test", k, r))
            if r <= 9:
                require(Q(value, (-4)**(len(g)-1)*scale*2048**r) == read(v),
                        ("physical test", k, r))
                if r < 9:
                    v = difference(base, 2, 3, v)
            out = [0]*(len(g)+1)
            for j, x in enumerate(g):
                for index, c in enumerate(scaled(k-1+5*r, j), j-2):
                    if c:
                        out[index] += x*c
            g = out
        print("PASS: nonzero integer tests through r=500 for end", k)


@lru_cache(None)
def operator(h, k, j):
    # Change from t=1/2-2 theta in the physical integer transfer to theta.
    out = defaultdict(Q)
    for i in range(j+1):
        x = Q(comb(j, i)*(-2)**i, 4**j)
        for l, w in enumerate(column(h, k, i)):
            for v in range(l+1):
                out[v] += x*w*Q(comb(l, v)*(-4)**v, 16**k*2**l)
    return {i: v for i, v in out.items() if v}


def quotient(poly):
    row = [0]*5
    for k, x in poly.items():
        row[k % 5] = (row[k % 5]+x.numerator*pow(x.denominator, -1, 5)) % 5
    return row


def bracket(h, k, j):
    out = defaultdict(Q)
    for a, b, sign in ((2, k, 1), (k, 2, -1)):
        for i, x in operator(h, b, j).items():
            for l, y in operator(h+b, a, i).items():
                out[l] += x*y*sign/(5 if k == 3 else 1)
    if k == 3:
        require({i: x for i, x in out.items() if x} ==
                {i: Q(c, 2048*5) for i, c in enumerate(scaled(h, j), j-2) if c}, "four entries")
    return quotient(out)


def basis(rows):
    pivots = {}
    for row in rows:
        v = list(row)
        for i in range(5):
            if not v[i]:
                continue
            if i not in pivots:
                pivots[i] = [x*pow(v[i], -1, 5) % 5 for x in v]
                break
            v = [(x-v[i]*y) % 5 for x, y in zip(v, pivots[i])]
    return list(pivots.values())


def multiply(rows, matrix):
    return [[sum(x*y for x, y in zip(v, col)) % 5 for col in zip(*matrix)] for v in rows]


def visible(space):
    return any(sum(v) % 5 for v in space)


def check_modular():
    L = {(k, h): [quotient(operator(h, k, j)) for j in range(5)]
         for k in (2, 3, 4) for h in range(5)}
    M = [[bracket(h, 3, j) for j in range(5)] for h in range(5)]
    J = [bracket(1, 4, j) for j in range(5)]
    for h in range(5):
        for k in (2, 3, 4):
            for j in range(5):
                require(quotient(operator(h+5, k, j)) == L[k, h][j] ==
                        quotient(operator(h, k, j+5)), "residue class")
    spaces = defaultdict(list)
    spaces[0, 2] = [[0, 4, 0, 0, 0]]
    spaces[0, 3] = [[0, 0, 1, 0, 0]]
    table = [[1, 1, 1, 0, 0], [2, 2, 2, 1, 1], [3, 2, 3, 2, 2],
             [4, 4, 4, 3, 3], [5, 5, 4, 4, 4]]
    for a in range(6):
        for k in range(2, 9):
            out = spaces[a, k]+multiply(spaces[a-1, k], M[(k-1) % 5])
            for j in (2, 3):
                out += multiply(spaces[a, k-j], L[j, (k-j-1) % 5])
            spaces[a, k] = basis(out)
            if a and k >= 4:
                n = table[a-1][k-4]
                require(len(spaces[a, k]) == n and visible(spaces[a, k]) == bool(n),
                        ("modular span", a, k))
    require(len(basis(M[4])) == len(basis(M[2])) == 5, "invertible")
    require(len(basis(M[3])) == len(basis(multiply(M[3], M[3]))) == 4, "stable image")
    for space in (M[3], multiply(M[3], L[2, 3]), L[2, 4], L[3, 4]):
        require(visible(space), "terminal evaluation")
    current = spaces[0, 3]
    start = spaces[0, 2]
    for i, target in enumerate((1, 2, 3, 4, 4, 5), 1):
        current = basis(multiply(current, M[2])+multiply(start, J))
        require(len(current) == target and visible(current), ("2,4 extra pair", i))
        start = multiply(start, M[1])
    print("PASS: all residue-space dimensions, nonzero evaluations and inductive inclusions.")


if __name__ == "__main__":
    recovery()
    check_swaps()
    check_modular()
    endpoint_tests()
