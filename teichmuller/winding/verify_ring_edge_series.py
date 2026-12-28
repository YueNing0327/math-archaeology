"""Standard-library checks for ring-edge-series.md.  Run python -B -O.

No motivic ranks are extrapolated from the generating series.  The only
arithmetic certificate for the 26-band upper bound is quadratic elimination.
"""
from fractions import Fraction
from functools import cache
from math import gcd, isqrt

from verify_ring_gap_six_lift import (
    CORES, SHAPES, core_depth, determinant, edges, evaluator, interpolate, nest,
    symbols, value,
)


def require(test, data):
    if not test:
        raise ArithmeticError(data)


def visible():
    for labels, expected in (("AB", -8), ("ABC", -16), ("EABCF", 299921640),
                             ("EAUBC", 19099240)):
        rows = [(SHAPES[label]+[0]*5)[:len(labels)] for label in labels]
        require(determinant(rows) == expected, ("minor", labels))
        print("one-slot minor:", labels, expected)


def double_slots(evaluate, name):
    """All degree <=4 jets, monomial key (u,v,T_center,T_left,T_right)."""
    r = core_depth(name)
    data = {}
    for a in range(r-1):
        for b in range(r-1-a):
            c = r-2-a-b
            samples = []
            for ratio in range(5):
                samples.append(interpolate([
                    value(evaluate, name, (1,)+(0,)*a+(x,)+(0,)*b+(ratio*x,)+(0,)*c)
                    for x in range(2*r+5)]))
                evaluate.cache_clear()
            for degree in range(5):
                for j, coeff in enumerate(interpolate([v[degree] for v in samples])):
                    if not coeff:
                        continue
                    i = degree-j
                    require(i > 0 and j > 0, (name, "not divisible by uv", i, j))
                    data[i, j, a, b, c] = coeff
    # Degree <=4 jets depend only on gaps, and reversing slots is
    # antisymmetric after replacing (h,k) by (-k,-h).
    derivative = {}
    for (i, j, a, b, c), coeff in data.items():
        require(data.get((j, i, c, b, a)) == (-1)**(r+1)*coeff, ("reversal", name))
        for pos in range(3):
            powers = [a, b, c]
            factor = powers[pos]
            if factor:
                powers[pos] -= 1
                key = (i, j, *powers)
                derivative[key] = derivative.get(key, 0)+factor*coeff
    require(not any(derivative.values()), ("gap translation", name))
    # h=0, k=1 is T_center=T_left=0, T_right=1.
    return {(i, j): v for (i, j, a, b, c), v in data.items() if a == b == 0}


def blind():
    evaluate = evaluator(symbols())
    edges(evaluate)
    first, second = [double_slots(evaluate, name) for name in "VW"]
    for pair in ((1, 1), (1, 2), (2, 1)):
        expected = -359905968 if pair == (2, 1) else 0
        require(first.get(pair, 0) == expected and second.get(pair, 0) == -4*expected,
                ("h=0", pair, first, second))
    fourth = {i: second.get((4-i, i), 0)+4*first.get((4-i, i), 0) for i in range(1, 4)}
    require(list(fourth.values()) == [364904662, 174954290, 0], ("jet", fourth))
    require(sum(2**i*x for i, x in fourth.items()) == 1429626484, ("order 4", fourth))
    print("two-slot leading jets at h=0 k=1:", -359905968, list(map(int, fourth.values())))
    pair_check(evaluate)


def pair_check(evaluate):
    # Cross-check the order and seam of two successive two-slot blocks.
    # Center first, T=(0,0,1,1,3), h=(0,1,0,2). Degree of [V,W] is 14+16.
    direct, predicted = [], []
    for x in range(31):
        def block(name, left, right, gap):
            size = core_depth(name)-2
            return gap**size*value(evaluate, name, (1, left*x, right*x)+(0,)*size)

        predicted.append(block("V", 1, 2, 1)*block("W", 3, 4, 2)
                         -block("W", 1, 2, 1)*block("V", 3, 4, 2))
        total = 0
        for a in range(8):
            for b in range(8-a):
                c = 7-a-b
                y = (1, x, 2*x)+(0,)*a+(3*x,)+(0,)*b+(4*x,)+(0,)*c
                total += 3**c*sum(n*m*evaluate((nest(f), nest(g)), y)
                                  for f, n in CORES["V"].items()
                                  for g, m in CORES["W"].items())
        direct.append(total)
        evaluate.cache_clear()
    result = interpolate(direct)[:8]
    require(result == interpolate(predicted)[:8] and result[6], ("two blocks", result))
    print("four slots [V,W] orders 6 and 7:", *map(int, result[6:]))


def cusp(j):
    return sum((j-3*b) % 2 == 0 for b in range(j//3+1))


def quadratic_column(a, b):
    # [X_a,X_b](1,z,0).  Degree bound 4+2(a+b).
    n, m = 2*a+2, 2*b+2
    return [(1-z)**n*(1-z**m)+z**n*((1-z)**m-1)+z**m-(1-z)**m
            for z in range(n+m+1)]


def quadratic_relations():
    preferred = (0, 1, 2, 4)

    def order(i):
        return preferred.index(i) if i in preferred else i+5

    leads = set()
    for j in range(1, 27):
        ordered = [tuple(sorted((a, j-a), key=order)) for a in range((j+1)//2)]
        ordered.sort(key=lambda p: order(p[0]))
        independent = {}
        heads = []
        for a, b in reversed(ordered):
            v = quadratic_column(a, b)
            for pivot in sorted(independent):
                if v[pivot]:
                    v = [x-v[pivot]*y for x, y in zip(v, independent[pivot])]
            if not any(v):
                heads.append((a, b))
                continue
            pivot = next(i for i, c in enumerate(v) if c)
            independent[pivot] = [Fraction(c, v[pivot]) for c in v]
        expected = [(a, j-a) for a in preferred[:cusp(j-3)]]
        require(heads[::-1] == expected, ("quadratic relations", j, heads, expected))
        leads.update(heads)
    require({a for a, b in leads}.isdisjoint(b for a, b in leads), "overlap")
    print("quadratic heads through offset 26:", len(leads), "first letters",
          sorted({a for a, b in leads}))


@cache
def mobius(n):
    result = 1
    for p in range(2, isqrt(n)+1):
        if n % p:
            continue
        n //= p
        if n % p == 0:
            return 0
        result = -result
    return result if n == 1 else -result


def series(kind, depth, offset):
    """Euler inversion via coefficients of -t d/dt log P."""
    if kind == "XYE":
        terms = [(1, 0, -1), (1, 1, -1), (4, 0, -1)]
    elif kind == "slots":
        terms = [(1, 0, -1), (4, 0, -1), (2, 1, -1), (5, 1, -1)]
        terms += [(t, 2, -1) for t in (2, 3, 4, 6)]
    else:
        require(kind in ("BK", "upper", "free"), kind)
        terms = [(1, j, -1) for j in range(offset+1)]
        terms += [(4, j, -cusp(j)) for j in range(offset+1) if cusp(j)]
        limit = {"BK": offset, "upper": 26, "free": 0}[kind]
        terms += [(2, j, cusp(j-3)) for j in range(3, limit+1) if cusp(j-3)]
    rows = [[0]*(offset+1) for _ in range(depth+1)]
    for d in range(1, depth+1):
        row = rows[d]
        for step, cost, coeff in terms:
            if step > d or cost > offset:
                continue
            if step == d:
                row[cost] -= d*coeff
                continue
            prev = rows[d-step]
            for j in range(cost, offset+1):
                row[j] -= coeff*prev[j-cost]
    for d in range(depth, 0, -1):
        for j in range(offset+1):
            g = gcd(d, j)
            number = sum(mobius(m)*rows[d//m][j//m] for m in range(1, g+1) if g % m == 0)
            require(number >= 0 and number % d == 0, ("PBW", kind, d, j))
            rows[d][j] = number//d
    return rows


GRID = {
    37: [1, 24, 165, 375, 276, 51], 38: [6, 78, 336, 484, 222, 19],
    39: [1, 26, 213, 564, 531, 144, 5], 40: [6, 94, 458, 799, 481, 73],
    41: [1, 30, 266, 834, 955, 367, 26], 42: [6, 111, 615, 1267, 970, 221, 6],
    43: [1, 33, 333, 1190, 1656, 827, 108], 44: [7, 128, 814, 1949, 1837, 588, 36],
    45: [1, 36, 409, 1672, 2740, 1749, 339, 8], 46: [7, 150, 1055, 2921, 3312, 1401, 154],
    47: [1, 40, 498, 2300, 4401, 3452, 945, 50],
    48: [7, 173, 1354, 4266, 5734, 3080, 516, 10],
    49: [1, 44, 600, 3113, 6855, 6491, 2343, 225],
    50: [8, 196, 1717, 6110, 9569, 6353, 1494, 69],
}


def counts():
    limit = 100
    xye, slots, bk, upper, free = [series(name, limit, 29)
                                   for name in ("XYE", "slots", "BK", "upper", "free")]
    a = [1]
    for d in range(1, limit+1):
        a.append(a[-1]+(a[d-4] if d >= 4 else 0))
        for j in range(30):
            require(slots[d][j] <= bk[d][j] <= upper[d][j] <= free[d][j],
                    ("bounds", d, j))
            if j <= 26:
                require(upper[d][j] == bk[d][j], ("26 bands", d, j))
        pair = sum(a[i]*a[d-2-i] for i in range(d-1))
        pair -= a[d//2-1] if d % 2 == 0 else 0
        expected = a[d]+pair//2
        require(xye[d][2] == pair//2 and expected == bk[d][2], ("j=2", d))
        require(slots[d][2] == expected-(d == 1)-(a[d-5] if d >= 5 else 0), ("slots", d))
        require(free[d][3]-bk[d][3] == (a[d-2] if d >= 2 else 0), ("j=3", d))
    for w, expected in GRID.items():
        actual = [bk[d][(w-3*d)//2] for d in range(2-w % 2, w//3+1, 2)]
        require(actual == expected, ("grid comparison", w, expected, actual))
    require(upper[2][27]-bk[2][27] == 5, "cutoff")
    require(bk[15][2] == 225, "W49")
    print("grid comparison (independent table, not recomputed here):", sum(map(len, GRID.values())), "cells")
    for d in (15, 25, 50, 100):
        for j in (2, 3, 4):
            print("d j XYE slots BK upper free:", d, j, *[row[d][j]
                  for row in (xye, slots, bk, upper, free)])


if __name__ == "__main__":
    visible()
    blind()
    quadratic_relations()
    counts()
    print("PASS")
