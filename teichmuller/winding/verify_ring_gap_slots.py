"""Check the ordered-slot dimensions and the first two-leaf obstruction.
Standard library. See ring-gap-slots.md.
"""
from collections import Counter
from itertools import combinations, product
from math import comb, prod

from verify_ring_gap_four import rank
from verify_ring_gap_five import compositions
from verify_ring_gap_star import make_evaluator


def require(ok, note):
    if not ok:
        raise ArithmeticError(note)


def dimension(t, d):
    return (sum(comb(t, j)*comb(t+d-j, t) for j in range(min(t, d)+1))
            - sum(comb(t-1, j)*(d-j) for j in range(min(t, d))))


def ranks():
    count = 0
    for n in range(1, 10):
        row = []
        for t in range(1, n+1):
            d = n-t
            # Each index (a0,b0,...) codes prod (1+x_i^2)^a_i x_i^b_i.
            columns = []
            for exponents in compositions(d, 2*t):
                a, b = exponents[0::2], exponents[1::2]
                columns.append({tuple(2*j+e for j, e in zip(indices, b)):
                                prod(comb(k, j) for k, j in zip(a, indices))
                                for indices in product(*(range(k+1) for k in a))})
            r = rank(columns)
            require(r == dimension(t, d), ("shape", n, t, r))
            row.append(len(columns)-r)
            count += 1
        print("offset", n, "losses:", row)
    print("PASS:", count, "exact slot ranks")


# (s0^a h0^b s1^c h1^d) -> coefficient.
RELATION = {(0, 4, 0, 0): 1, (0, 2, 0, 2): -2, (0, 0, 0, 4): 1,
            (2, 0, 0, 2): 1, (1, 2, 1, 0): -1, (1, 0, 1, 2): -1, (0, 2, 2, 0): 1}


def delta(plain, n):
    for _ in range(n):
        plain = ("X", plain)
    return plain


def core(a, b):
    # Twice C_{a,b}, written as an integer sum of ordinary bracket trees.
    A = ("X", "Y")
    terms = [(A, 2)] if b % 2 == 0 else [(("Y", A), 2), (("X", ("X", "Z")), -1)]
    for _ in range(b//2):
        terms = [(tree, sign*w) for x, w in terms
                 for tree, sign in ((("Y", ("Y", x)), 1), (("X", ("Z", x)), -1))]
    for _ in range(a):
        terms = [(("Y", x), w) for x, w in terms]
    return terms


def obstruction(k, aligned=False):
    # Four times P_k or the aligned two-leaf family.
    terms = Counter()
    for (a, b, c, d), coefficient in RELATION.items():
        for x, u in core(a, b):
            for y, v in core(c, d):
                if aligned:
                    terms[(delta(x, 4-a-b), delta(y, k-8-c-d))] += coefficient*u*v
                else:
                    terms[(delta(x, k-8), y)] += (-1)**(c+d)*coefficient*u*v
    return [(x, c) for x, c in terms.items() if c]


def measure(k, positions, tags, order, aligned=False):
    evaluate = make_evaluator({"X": ((2, 1),), "Y": ((4, 1),), "Z": ((6, 1),)}, order)
    terms = obstruction(k, aligned)
    result = [0]*(order+1)
    for i, j in combinations(range(1, k+1), 2):
        points = [(0, 0)]*(k+1)
        points[0], points[i], points[j] = positions
        scale = tags[0]**(i-1)*tags[1]**(j-i-1)*tags[2]**(k-j)
        if not scale:
            continue
        for tree, c in terms:
            for r, value in enumerate(evaluate(tree, tuple(points))):
                result[r] += c*scale*value
    evaluate.cache_clear()
    return result


def matrix_test(k):
    # Diagonal differences and superdiagonal entries at the two independent slots.
    def matrix(a, b, c, d):
        return ((a+b, c, 0), (0, b, d), (0, 0, 0))

    letters = {"X": matrix(1, -1, 0, 0), "Y": matrix(1, 0, 1, -1),
               "Z": matrix(1, 1, 2, 2)}

    def evaluate(tree):
        if isinstance(tree, str):
            return letters[tree]
        f, g = map(evaluate, tree)
        return tuple(tuple(sum(f[i][r]*g[r][j]-g[i][r]*f[r][j] for r in range(3))
                           for j in range(3)) for i in range(3))

    val = sum(c*evaluate(t)[0][2] for t, c in obstruction(k))
    require(val == 16, ("matrix", k, val))
    if k >= 13:
        other = sum(c*evaluate(t)[0][2] for t, c in obstruction(k, True))
        require(other == -16, ("aligned matrix", k, other))


def aligned_check():
    # Keep the two possible repeated roots from deleting a middle point.
    # The order-seven recurrence in ring-gap-align.md needs n = 0,...,6.
    values = []
    for n in range(8):
        k = n+12
        ev = make_evaluator({"X": ((2, 1),), "Y": ((4, 1),), "Z": ((6, 1),)}, 0)
        coords = ((1, 0), (3, 0), (2, 0), (4, 0))+((0, 0),)*(k-3)
        value = sum(c*ev(tree, coords)[0] for tree, c in obstruction(k, True))
        require(value == 4*18353529815040000*(7**n-8**n), ("four points", k, value))
        values.append(value//4)
        ev.cache_clear()
        if n % 2:
            matrix_test(k)
            for tags in ((1, 2, 4), (-1, 5, 2)):
                require(measure(k, ((2, 0), (3, 0), (7, 0)), tags, 0, True) == [0],
                        ("aligned three sites", k, tags))
    print("PASS: aligned obstruction, four-position initial values:", values[:7])


def run():
    ranks()
    aligned_check()
    for k in (9, 11, 13):
        matrix_test(k)
        for x, y, w in ((2, 3, 7), (1, -3, 5)):
            d0, d1 = y*y-w*w, w*w-x*x
            tags = (1+d0, 1+d0+d1, 1)
            require(measure(k, ((x, 0), (y, 0), (w, 0)), tags, 0) == [0],
                    ("on hyperplane", k, x, y, w))
        value = measure(k, ((0, 1), (0, 2), (1, 0)), (-1, -3, 0), 4)
        require(value == [0]*4+[4*864*(1-2**(k-8))], ("off hyperplane", k, value))
        print("PASS: length", k, "two zero evaluations, fourth coefficient", value[-1]//4,
              "and triangular-matrix obstruction")


if __name__ == "__main__":
    run()
