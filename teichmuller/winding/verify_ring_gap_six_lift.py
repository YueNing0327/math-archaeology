"""Exact checks for ring-gap-six-lift.md. No assumption on the N=6 first layer.

Run: python -B -O verify_ring_gap_six_lift.py   (standard library only).
"""
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, isqrt, prod

from verify_ring_gap_five import compositions, nest
from verify_ring_gap_five_lift import determinant, generators, relation, translate
from verify_ring_gap_four import rank as rational_rank
from verify_ring_gap_four_seed import ihara, rank
from verify_ring_slope_upper import lifts


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def symbols():
    table = generators()  # Odd weights 3 through 13, through depth three.
    second, third, dimension = lifts(15)
    triples = ((0, 1, 2), (1, 0, 2))
    minor = determinant([[ihara(word, (0, 1, 2, j)) for word in triples] for j in (4, 5)])
    require(dimension == 2 and minor == -117050572800, ("weight 15", dimension, minor))
    table[15, 1] = translate({(14,): 1})
    table[15, 2] = translate({(i, 13-i): c for i, c in enumerate(second)})
    table[15, 3] = translate({(i, j, 12-i-j): c for (i, j), c in third.items()})
    # relation() tests both lower layers, rotation, reversal, single sites
    # and the integrality of every scaled coefficient in depth four.
    return {
        "E": relation(table, [(3, 9, 1), (5, 7, -3)], 144),
        "F": relation(table, [(3, 13, 2), (5, 11, -7), (7, 9, 11)], 288),
        "G": relation(table, [(3, 15, 8), (5, 13, -25), (7, 11, 26)], 720),
    }


@cache
def depth(term):
    if isinstance(term, str):
        return 4 if term in "EFG" else 1
    return depth(term[0])+depth(term[1])


def evaluator(markers):
    # Non-cyclic action in the original coordinates, not the star formula.
    @cache
    def restricted(name, indices):
        return [(tuple(word[i] for i in indices), c)
                for word, c in markers[name].items()
                if all(i in indices or not word[i] for i in range(5))]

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
        if isinstance(term, str):
            if term in markers:
                indices = tuple(i for i, x in enumerate(y) if x)
                powers = [[y[i]**j for j in range(15)] for i in indices]
                return sum(c*prod(row[a] for row, a in zip(powers, word))
                           for word, c in restricted(term, indices))
            return (y[1]-y[0])**(2+2*"XYZH".index(term))
        f, g = term
        return action(f, g, y)-action(g, f, y)

    return evaluate


def multiply(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


S, P, Q, ELL = [1, 0, 1], [2, -2, 2], [1, -1, 1], [2, -5, 2]
SHAPES = {
    "A": ELL, "B": multiply(P, ELL), "C": multiply(S, ELL),
    "D": multiply(multiply(Q, Q), ELL), "M": multiply(multiply(P, S), ELL),
    "N": multiply(multiply(S, S), ELL), "E": [691], "U": [691, 0, 691],
    "F": [63070, -162081, 148006, -162081, 63070],
}
COST = dict(A=1, B=2, C=2, D=3, M=3, N=3, E=0, U=1, F=2, V=2, W=2)
CORES = {letter: {word: 1} for letter, word in zip(
    "ABCDMNEUF", ("XY", "XZ", "YXY", "YZ", "YXZ", "YYXY", "E", "YE", "F"))}
CORES["V"] = {"ZE": 14468, "XXXXZ": 11576323, "XXYXY": 124383455, "XF": -4837}
CORES["W"] = {"YYE": 43404, "XXXXXZ": 37773515, "XXXYXY": 454224013, "XXF": -17275}


def core_depth(name):
    return depth(nest(next(iter(CORES[name]))))


def value(evaluate, name, y, left=None):
    return sum(c*evaluate(nest(word) if left is None else (left, nest(word)), y)
               for word, c in CORES[name].items())


def edges(evaluate):
    for name, terms in CORES.items():
        r = core_depth(name)
        degree = 2*r+2*COST[name]
        for word in terms:
            weight = sum({"X": 3, "Y": 5, "Z": 7, "E": 12, "F": 16}[x] for x in word)
            require(depth(nest(word)) == r and weight == degree+r, ("grading", name, word))
        shape = SHAPES.get(name, [])
        require(not shape or 3+2*(r-2)+len(shape)-1 <= degree, ("degree", name))
        for u in range(degree+1):
            predicted = u*(1-u*u)*(u*u-1)**(r-2)*sum(c*u**j for j, c in enumerate(shape))
            for gap in range(r):
                y = (1,)+(0,)*gap+(u,)+(0,)*(r-1-gap)
                require(value(evaluate, name, y) == predicted*(-1)**gap*comb(r-1, gap),
                        ("edge", name, gap, u))
        evaluate.cache_clear()
    print("All placements of two sites: nine shapes and two blind cores.")


def star_ranks():
    for t, order, size in ((2, 5, 16), (3, 4, 16), (4, 1, 4)):
        rows = []
        for word in product(SHAPES, repeat=t):
            if sum(COST[x] for x in word) != 3 or sum(x in "EUF" for x in word) > 1:
                continue
            rows.append({indices: prod(SHAPES[x][i] for x, i in zip(word, indices))
                         for indices in product(*(range(len(SHAPES[x])) for x in word))
                         if sum(indices) <= order})
        require(rational_rank(rows) == len(rows) == size, ("star rank", t))
        print("Leaves, jet order, rank:", t, order, size)


def free_minors(evaluate):
    # G has cost three and never occurs in a multi-leaf step above.
    # Check its additional edge formula separately, through degree 14.
    g = [-166290, 1177755, -621305, -1881755, -621305, 1177755, -166290]
    for u in range(15):
        predicted = u*(1-u*u)**3*sum(c*u**j for j, c in enumerate(g))
        for gap in range(4):
            y = (1,)+(0,)*gap+(u,)+(0,)*(3-gap)
            require(evaluate("G", y) == predicted*(-1)**gap*comb(3, gap), ("G", gap, u))
    evaluate.cache_clear()
    markers = [SHAPES["E"], SHAPES["F"], g]
    for shapes, expected in (([ELL, SHAPES["E"]], 3455),
                             (markers, -50866631940075),
                             ([multiply(multiply(S, S), SHAPES["D"])]+markers, 3094639966834080)):
        size = len(shapes)
        minor = determinant([(shape+[0]*size)[:size] for shape in shapes])
        require(minor == expected, ("free minor", size, minor))
        print("Free-family edge determinant of size", size, ":", minor)


def interpolate(values):
    # Exact coefficients for a polynomial known to have degree < len(values).
    coefficients = []
    basis = [1]
    for n, val in enumerate(values):
        residual = val-sum(c*n**j for j, c in enumerate(coefficients))
        leading = Fraction(residual, sum(c*n**j for j, c in enumerate(basis)))
        coefficients.append(0)
        for j, c in enumerate(basis):
            coefficients[j] += leading*c
        basis = [b-n*a for a, b in zip(basis+[0], [0]+basis)]
    return coefficients


def missing_gap(evaluate):
    data = []
    for name, a, b in (("V", -719811936, 3609057068), ("W", 2879247744, -13006601788)):
        r = core_depth(name)
        coefficients = interpolate([value(evaluate, name, (x, 2*x)+(0,)*(r-2)+(1,))
                                    for x in range(2*r+5)])
        require(coefficients[:5] == [0, 0, 0, a, b], ("blind core", name, coefficients))
        data.append([a, b])
        # Independent sign/placement check for the whole bracket. Clear
        # ((4*x*x-1)*(9*x*x-1))^(d-3); numerator degree <= 4*d.
        for d in (8, 9):
            left = nest("X"*(d-r-1)+"Y")
            require(depth(left)+r == d, ("gap depth", d, name))
            values = []
            for x in range(4*d+1):
                total = 0
                for gap in range(d-2):
                    rest = d-3-gap
                    y = (x, 2*x)+(0,)*gap+(3*x,)+(0,)*rest+(1,)
                    total += value(evaluate, name, y, left)*(9*x*x-1)**gap*(5*x*x)**rest
                values.append(total)
                evaluate.cache_clear()
            result = interpolate(values)
            require(result[:6] == [0]*4+[(-1)**(d+1)*c for c in (6*a, 6*b-45*a)],
                    ("full bracket", name, d, result[:6]))
    require(determinant(data), ("singular", data))
    print("Missing gap determinant:", determinant(data), "; full brackets d=8,9 checked.")


def seeds(evaluate):
    prime = 1000003
    require(all(prime % j for j in range(2, isqrt(prime)+1)), "prime")
    for d in range(4, 8):
        ordinary = ["".join("XYZH"[i] for i in w) for w in compositions(3, d)]
        dimension = sum(all(w < w[j:]+w[:j] for j in range(1, d)) for w in ordinary)
        marked = ["".join("XYZH"[i] for i in w)+name for name, n in zip("EFG", (3, 1, 0))
                  for w in compositions(n, d-4)]
        terms = [nest(w) for w in ordinary+marked]
        require(all(depth(term) == d for term in terms), ("seed depth", d))
        ideal = 1+max(d-5, 0)
        expected = dimension+len(marked)-ideal
        rows = []
        for t in range(2, expected+2):
            y = tuple(t**i for i in range(d+1))
            rows.append([evaluate(term, y) for term in terms])
            evaluate.cache_clear()
        image = rank(rows, prime)
        require(image == expected, ("seed", d, image, expected))
        print("d, ordinary, marked, ideal, image:", d, dimension, len(marked), ideal, image)


if __name__ == "__main__":
    evaluate = evaluator(symbols())
    edges(evaluate)
    star_ranks()
    missing_gap(evaluate)
    seeds(evaluate)
    free_minors(evaluate)
    print("PASS: fixed lifts, shapes, jets, missing gap, all four seeds, three free families.")
