"""Exact checks for ring-gap-five-lift.md; standard library only.

Run python -B -O verify_ring_gap_five_lift.py.  The leading kernel at
index five is NOT assumed in these checks of the second layer.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, prod

from verify_ring_gap_four_seed import add_action, ihara
from verify_ring_slope_upper import lifts


def require(test, context):
    if not test:
        raise ArithmeticError(context)


def determinant(matrix):
    rows = [list(map(Fraction, row)) for row in matrix]
    size = len(rows)
    require(all(len(row) == size for row in rows), "not square")
    value = 1
    for i in range(size):
        j = next((j for j in range(i, size) if rows[j][i]), None)
        if j is None:
            return 0
        if i != j:
            rows[i], rows[j] = rows[j], rows[i]
            value = -value
        pivot = rows[i][i]
        value *= pivot
        for j in range(i+1, size):
            ratio = rows[j][i]/pivot
            rows[j] = [a-ratio*b for a, b in zip(rows[j], rows[i])]
    return value


def translate(reduced):
    # Restore y_0: every reduced monomial becomes prod (y_i-y_0)^a_i.
    result = Counter()
    for powers, coefficient in reduced.items():
        for keep in product(*(range(a+1) for a in powers)):
            moved = sum(powers)-sum(keep)
            factor = prod(comb(a, b) for a, b in zip(powers, keep))
            result[(moved,)+keep] += coefficient*(-1)**moved*factor
    return result


def generators():
    # Certify the dimensions of the homogeneous depth-three ambiguities
    # by actual triple brackets of the given depth-one generators.
    basis = {11: [(0, 0, 1)], 13: [(0, 0, 2), (1, 0, 1)]}
    table = {}
    for weight in range(3, 14, 2):
        second, third, dimension = lifts(weight)
        words = basis.get(weight, [])
        require(dimension == len(words), ("depth three", weight))
        require(determinant([[ihara(word, (0, 1, 2, j)) for word in words]
                             for j in range(4, 4+dimension)]), ("triples", weight))
        table[weight, 1] = translate({(weight-1,): 1})
        table[weight, 2] = translate({(i, weight-2-i): c for i, c in enumerate(second)})
        table[weight, 3] = translate({(i, j, weight-3-i-j): c for (i, j), c in third.items()})
    return table


def relation(table, terms, scale):
    weight = terms[0][0]+terms[0][1]
    for depth in (2, 3, 4):
        bracket = Counter()
        for a, b, scalar in terms:
            require(a+b == weight, "mixed weight")
            for i in range(1, depth):
                left, right = table[a, i], table[b, depth-i]
                add_action(bracket, left, right, scalar)
                add_action(bracket, right, left, -scalar)
        require(len(bracket) == comb(weight, depth), ("incomplete", weight, depth))
        if depth < 4:
            require(not any(bracket.values()), ("lower layer", weight, depth))
    result = {}
    for word, coefficient in bracket.items():
        require(bracket[word[1:]+word[:1]] == coefficient, ("cyclic", weight, word))
        require(bracket[word[::-1]] == -coefficient, ("reverse", weight, word))
        require(word.count(0) < 4 or not coefficient, ("single position", weight, word))
        if coefficient:
            value = coefficient*scale
            require(value.denominator == 1, ("scale", weight, word))
            result[word] = int(value)
    print("weight", weight, "zero layers 2,3; cyclic and antisymmetric in layer 4;",
          len(result), "nonzero of", len(bracket))
    return result


def edge_check(symbol):
    # All two-position coefficients of 144 E, including every possible gap.
    for start, gap, j in product(range(5), range(4), range(9)):
        powers = [0]*5
        powers[start] = 8-j
        powers[(start+gap+1) % 5] = j
        expected = 0
        if j % 2:
            expected = 691*(-1)**(gap+j//2)*comb(3, gap)*comb(3, j//2)
        require(symbol.get(tuple(powers), 0) == expected, ("E edge", start, gap, j))


def jet_check():
    def multiply(a, b):
        out = [0]*(len(a)+len(b)-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i+j] += x*y
        return out

    one, s, p, ell = [1], [1, 0, 1], [2, -2, 2], [2, -5, 2]
    pl, sl = multiply(p, ell), multiply(s, ell)
    # Divide each column by its fixed z powers and any factor 691/144.
    # Multiply all columns by ell(u)ell(v). Order: AA, BE, EB, CE, EC, AU, UA
    # where U denotes [Y,E].
    columns = [(ell, ell), (pl, one), (one, pl), (sl, one), (one, sl),
               (ell, s), (s, ell)]
    orders = [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2)]
    matrix = [[(a[i] if i < len(a) else 0)*(b[j] if j < len(b) else 0)
               for a, b in columns] for i, j in orders]
    require(determinant(matrix) == -170000, "two-leaf minor")
    print("two-leaf determinant:", determinant(matrix))


def candidates(k):
    def delta(n, term):
        for _ in range(n):
            term = ("X", term)
        return term

    yield delta(k+1, "Z")
    for i in range((k+1)//2):
        yield (delta(i, "Y"), delta(k-i, "Y"))
    yield delta(k-2, "F")
    for name, count in (("Z", 1), ("Y", 2)):
        for indices in combinations(range(k-2), count):
            term = "E"
            for i in range(k-2):
                term = (name if i in indices else "X", term)
            yield term


def seed_check(symbols):
    # Direct non-cyclic Ihara evaluations. No sparse-position formulas.
    @cache
    def depth(term):
        if isinstance(term, str):
            return 4 if term in symbols else 1
        return depth(term[0])+depth(term[1])

    def action(f, g, y):
        r = depth(f)
        total = 0
        for i in range(depth(g)+1):
            val = evaluate(g, y[:i+1]+y[i+r+1:])
            if i:
                val -= evaluate(g, y[:i]+y[i+r:])
            total += evaluate(f, y[i:i+r+1])*val
        return total

    @cache
    def evaluate(term, y):
        if term in symbols:
            return sum(c*prod(x**a for x, a in zip(y, word))
                       for word, c in symbols[term].items())
        if isinstance(term, str):
            return (y[1]-y[0])**{"X": 2, "Y": 4, "Z": 6}[term]
        f, g = term
        return action(f, g, y)-action(g, f, y)

    for k, size in ((2, 3), (3, 5), (4, 7)):
        terms = list(candidates(k))
        require(len(terms) == size and all(depth(t) == k+2 for t in terms), ("seeds", k))
        points = [tuple(t**j for j in range(k+3)) for t in range(2, size+2)]
        value = determinant([[evaluate(term, y) for term in terms] for y in points])
        require(value and value.denominator == 1, ("seed determinant", k))
        print("k", k, "rank", size, "integer determinant mod 1000003:", int(value) % 1000003)
        evaluate.cache_clear()


if __name__ == "__main__":
    table = generators()
    e = relation(table, [(3, 9, 1), (5, 7, -3)], 144)
    f = relation(table, [(3, 13, 2), (5, 11, -7), (7, 9, 11)], 288)
    edge_check(e)
    jet_check()
    seed_check({"E": e, "F": f})
    print("PASS: depth-four lifts, E symbol, two-leaf minor, all three seeds.")
