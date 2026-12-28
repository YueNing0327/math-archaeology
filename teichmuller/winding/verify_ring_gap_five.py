"""Finite base cases, two-site blind combinations and missing-gap checks.
Run with python -B -O verify_ring_gap_five.py. See ring-gap-five.md.
"""
from collections import Counter
from itertools import product
from math import comb, isqrt, prod

from verify_ring_gap_four import mul, rank as rational_rank
from verify_ring_gap_four_seed import ihara, rank
from verify_ring_gap_star import make_evaluator


def require(ok, note):
    if not ok:
        raise ArithmeticError(note)


def compositions(n, k):
    if k == 0:
        if n == 0:
            yield ()
        return
    for j in range(n+1):
        for tail in compositions(n-j, k-1):
            yield (j,)+tail


def relations(k):
    if k < 2:
        return
    for offset, base in ((2, [(0, 3, 1), (1, 2, -3)]),
                         (0, [(0, 5, 2), (1, 4, -7), (2, 3, 11)])):
        for prefix in compositions(offset, k-2):
            row = Counter()
            for a, b, c in base:
                row[(a, b)] += c
                row[(b, a)] -= c
            for letter in prefix:
                out = Counter()
                for word, c in row.items():
                    out[(letter,)+word] += c
                    out[word+(letter,)] -= c
                row = out
            yield row


def seeds():
    prime = 1000003
    require(all(prime % d for d in range(2, isqrt(prime)+1)), "prime")
    for i in range(15):
        p = (0, i, 1)
        require(ihara((0, 3), p) == 3*ihara((1, 2), p), "R")
        require(2*ihara((0, 5), p)-7*ihara((1, 4), p)+11*ihara((2, 3), p) == 0, "S")
    for k in range(1, 7):
        rows = list(compositions(5, k))
        dim = sum(all(w < w[j:]+w[:j] for j in range(1, k)) for w in rows)
        ideal = rank(([r[w] for w in rows] for r in relations(k)), prime)
        matrix = []
        for t in range(2, dim+2):
            p = tuple(pow(t, j, prime) for j in range(k+1))
            matrix.append([ihara(w, p) for w in rows])
            ihara.cache_clear()
        image = rank(matrix, prime)
        require(ideal+image == dim, ("seed", k))
        print("length, free, ideal, image:", k, dim, ideal, image)


U = {"ZXZ": 3, "YYZ": -12, "XXI": 1, "XYH": 1}
V = {"YYYXY": 1, "XYYXZ": -2, "XXYYZ": 5, "XXXYH": -1}
LETTERS = "XYZHIJ"


def extract():
    # Degree at most 18 on (1, u). Every placement of the other zero sites.
    for u in range(-10, 11):
        s, q = 1+u*u, 1+u*u-u
        e = u*u*(1-u)**2
        shapes = {"XI": 4*q**3+e, "YH": 2*q**3-e, "YYZ": s*q*q,
                  "YYXZ": 2*q*s*s, "ZXZ": 2*q*(s*s-u*u), "YYYXY": s**3}
        f = u*(1-u*u)*(2*s-5*u)
        for tag, h in shapes.items():
            n = len(tag)
            for j in range(n):
                p = (1,)+(0,)*j+(u,)+(0,)*(n-1-j)
                predicted = f*(u*u-1)**(n-2)*h*(-1)**j*comb(n-1, j)
                require(ihara(tuple(LETTERS.index(x) for x in tag), p) == predicted,
                        ("single", tag, u, j))
        for core in (U, V):
            n = len(next(iter(core)))
            for j in range(n):
                p = (1,)+(0,)*j+(u,)+(0,)*(n-1-j)
                require(sum(a*ihara(tuple(LETTERS.index(x) for x in name), p)
                            for name, a in core.items()) == 0, ("blind", core, j, u))
        ihara.cache_clear()
    print("PASS: six leaf types and two blind combinations on two positions.")


def star_ranks():
    for t, expected in ((2, 20), (3, 21), (4, 8), (5, 1)):
        rows = []
        for d in compositions(5-t, t):
            for h in product(*(range(n+1) for n in d)):
                rows.append({tuple(2*a+b for a, b in zip(i, h)):
                             prod(comb(n-j, a) for n, j, a in zip(d, h, i))
                             for i in product(*(range(n-j+1) for n, j in zip(d, h)))})
        require(rational_rank(rows) == len(rows) == expected, ("star slots", t))
        print("slots and rank:", t, expected)


def nest(word):
    return word[0] if len(word) == 1 else (word[0], nest(word[1:]))


def missing_gap():
    # x=(eps,2eps,3eps,1); d0=0, d1=1/(4eps^2-1), d2=-1/(9eps^2-1)
    # and T3=T0=0. Compute through order 5 in Z[eps].
    order = 5
    one = (1, 0, 0, 0, 0, 0)
    t1, t2 = (-1, 0, -4, 0, -16, 0), (0, 0, 5, 0, 65, 0)
    for core, first, value in ((U, 4, -96), (V, 3, 16)):
        ev = make_evaluator({x: ((2*i, 1),) for i, x in enumerate(LETTERS, 1)}, order)
        r = len(next(iter(core)))
        points = ((0, 1), (0, 2))+((0, 0),)*(r-2)+((1, 0),)
        coeff = [sum(c*ev(nest(word), points)[i] for word, c in core.items())
                 for i in range(first+1)]
        require(coeff == [0]*first+[value], ("first", core, coeff))
        for k in range(7, 11):
            n = k-r-2
            left = nest("X"*(n+1)+"Y")
            total = [0]*(order+1)
            for gap in range(k-2):
                rest = k-3-gap
                coords = ((0, 1), (0, 2))+((0, 0),)*gap+((0, 3),)+((0, 0),)*rest+((1, 0),)
                weight = one
                for factor in [t1]*gap+[t2]*rest:
                    weight = mul(weight, factor, order)
                for word, c in core.items():
                    row = ev((left, nest(word)), coords)
                    for j, a in enumerate(mul(row, weight, order)):
                        total[j] += c*a
            require(total[:first+2] == [0]*(first+1)+[6*(-1)**n*value],
                    ("marked bracket", k, first, total))
        ev.cache_clear()
        print("PASS: missing-gap first coefficient", value, "and lengths 7 through 10")


if __name__ == "__main__":
    seeds()
    extract()
    star_ranks()
    missing_gap()
