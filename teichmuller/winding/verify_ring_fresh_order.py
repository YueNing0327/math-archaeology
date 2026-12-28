"""Offset six, length >= 12: the two-leaf certificate and sparse checks.
Uses integer non-cyclic Ihara evaluation.  Run python -B -O verify_ring_fresh_order.py.
"""
from functools import cache
from itertools import permutations
from math import isqrt, prod
from random import Random

from verify_ring_gap_four import mul
from verify_ring_gap_four_seed import rank
from verify_ring_gap_five import U, V, compositions, nest
from verify_ring_gap_slots import delta, obstruction
from verify_ring_gap_star import depth, make_evaluator


def require(ok, context):
    if not ok:
        raise ArithmeticError(context)


LETTERS = "XYZHIJ"
GEN = {name: ((2*i+2, 1),) for i, name in enumerate(LETTERS)}


def partitions(n, least=1):
    if not n:
        yield ""
    for i in range(least, n+1):
        for tail in partitions(n-i, i):
            yield LETTERS[i]+tail


def cores(a):
    for j in (1, 2, 4):
        for outer in partitions(a-j):
            yield nest("X"*(4-len(outer))+outer+"X"+LETTERS[j])


def columns(sign):
    for a in (1, 2, 3):
        for i, left in enumerate(cores(a)):
            for j, right in enumerate(cores(6-a)):
                if a < 3 or i < j or (i == j and sign > 0):
                    yield left, right


def rank_certificate():
    prime = 1000003
    require(all(prime % i for i in range(2, isqrt(prime)+1)), "prime")
    sizes = [len(list(cores(i))) for i in range(1, 6)]
    require(sizes == [1, 2, 3, 6, 9], sizes)
    print("offsets 1..5, six-letter cores:", sizes)
    generator = Random(701)
    points = [generator.sample(range(3, 500), 3) for _ in range(32)]
    direct = make_evaluator(GEN, 0)
    jet = make_evaluator(GEN, 7)
    center, zero = (1, 0), (0, 0)
    for sign, expected in ((1, (18, 18, 18, 18, 18, 19, 23, 26, 27)),
                           (-1, (16, 16, 16, 16, 16, 17, 20, 23, 24))):
        pairs = list(columns(sign))
        rows = []
        jets = [[] for _ in range(8)]
        for u, v, w in points:
            def edge(c, t):
                return direct(c, (center, (t, 0))+(zero,)*5)[0]

            @cache
            def product_jet(c, d):
                triple = jet(c, ((0, u), (0, v))+(zero,)*4+(center,))
                pair = jet(d, (center, (0, w))+(zero,)*5)
                return mul(triple, pair, 7)

            rows.append([edge(c, u)*edge(d, v)+sign*edge(d, u)*edge(c, v)
                         for c, d in pairs])
            for degree in range(8):
                jets[degree].append([product_jet(c, d)[degree]
                                     + sign*product_jet(d, c)[degree] for c, d in pairs])
            jet.cache_clear()
            direct.cache_clear()
        ranks = [rank(rows, prime)]
        for block in jets:
            rows.extend(block)
            ranks.append(rank(rows, prime))
        require(tuple(ranks) == expected and ranks[-1] == len(pairs), (sign, ranks))
        print("exchange sign", sign, "columns", len(pairs), "modular ranks", ranks)


# The next checks do not enter the finite rank certificate.
def value_at(tree, sites, tags, evaluate):
    n = depth(tree)+1
    total = 0
    for gaps in compositions(n-len(sites), len(sites)):
        coords = sum((((p, 0),)+((0, 0),)*g for p, g in zip(sites, gaps)), ())
        total += prod(t**g for t, g in zip(tags, gaps))*evaluate(tree, coords)[0]
    return total


def path_check():
    # Edge E(p,q,I) uses the total gap increment on the q-side of the cut.
    paths = []
    for a, b, c, d in permutations(range(4)):
        if a > d or (abs(a-b) == 2 and abs(c-d) == 2):
            continue
        orientation = (1 if (a-b) % 4 == 1 else -1)*(1 if (b-c) % 4 < (d-c) % 4 else -1)
        opposite = (1 if (d-c) % 4 == 1 else -1)*(1 if (a-b) % 4 < (c-b) % 4 else -1)
        require(orientation == -opposite, "end signs")
        paths.append((a, b, c, d, orientation))
    require(len(paths) == 8, "paths")
    print("noncrossing paths:", paths)
    inputs = (("XY", "YXZ", "XYXZ"), ("YXY", "XYZ", "XXXY"),
              ("XYH", "XYYXY", "XY"), ("XYYZ", "YYXY", "XXXY"),
              ("YXY", "XYXY", "XXYXZ"))
    count = 0
    for sites, tags in (((2, 3, 7, 11), (2, -3, 1, 4)),
                        ((-5, 4, 3, 1), (0, 8, -7, 0))):
        inc = [tags[j]-tags[j-1] for j in range(4)]
        evaluate = make_evaluator(GEN, 0)

        @cache
        def edge(word, e):
            p, q, h = e
            return h**(len(word)-1)*evaluate(nest(word),
                ((sites[p], 0), (sites[q], 0))+((0, 0),)*(len(word)-1))[0]

        for f, g, h in inputs:
            def tensor(e1, e2, e3):
                def minor(l, r):
                    return edge(g, l)*edge(h, r)-edge(h, l)*edge(g, r)
                return edge(f, e1)*minor(e2, e3)-minor(e1, e2)*edge(f, e3)

            prediction = sum(tensor(*[(center, j, inc[j]) for j in
                                      ((center+i) % 4 for i in (1, 2, 3))])
                             for center in range(4))
            for a, b, c, d, sign in paths:
                prediction += sign*tensor((b, a, inc[a]), (c, b, inc[a]+inc[b]), (c, d, inc[d]))
            direct = value_at((nest(f), (nest(g), nest(h))), sites, tags, evaluate)
            require(direct == prediction and direct, ("path", f, g, h, direct, prediction))
            count += 1
        evaluate.cache_clear()
    # U_i = 0,1,2,3 gives the rows (1,s,h^2)=(1,1,0),(1,3,2),(1,5,6).
    require((2*6-2*4) % 5 == 4, "path determinant")
    print("PASS: paths + stars vs direct four-site values:", count)


def plus(rows, order):
    out = [0]*(order+1)
    for coeff, series in rows:
        for j, value in enumerate(series):
            out[j] += coeff*value
    return tuple(out)


def powers(base, exponent, order):
    result = (1,)+(0,)*order
    for _ in range(exponent):
        result = mul(result, base, order)
    return result


def gap_check():
    # First gap increment zero. Tail tag and initial tag vanish. Each
    # intermediate tag is the sum z_i / (u_i^2 eps^2 - 1).
    count = 0
    for slopes, z, order in (((1, 2, 3), (0, 1, -1), 7),
                             ((1, 2, 3, -4), (0, 2, 3, -5), 6)):
        ev = make_evaluator(GEN, order)
        zero, center = (0, 0), (1, 0)
        tags = []
        current = (0,)*(order+1)
        for v, b in zip(slopes, z):
            current = tuple(a if j % 2 else a-b*v**j for j, a in enumerate(current))
            tags.append(current)

        def measure(terms):
            total = []
            for tree, multiplier in terms:
                for gaps in compositions(depth(tree)-len(slopes), len(slopes)-1):
                    points = ((0, slopes[0]),)
                    factor = (1,)+(0,)*order
                    for v, gap, tag in zip(slopes[1:], gaps, tags[1:]):
                        points += ((0, v),)+(zero,)*gap
                        factor = mul(factor, powers(tag, gap, order), order)
                    if any(factor):
                        total.append((multiplier, mul(factor, ev(tree, points+(center,)), order)))
            return plus(total, order)

        if len(slopes) == 3:
            for n in (1, 2, 3):
                sign = (-1)**(n+1)
                cases = []
                for core in (U, V):
                    aligned = [(delta(nest(w), 6-len(w)), c) for w, c in core.items()]
                    right = delta(nest("YXY"), 3)
                    cases.append([((l, delta(right, n)), c) for l, c in aligned]
                                 + [((right, delta(l, n)), sign*c) for l, c in aligned])
                if n % 2:
                    cases.append(obstruction(12+n, True))
                for terms in cases:
                    def strip(tree):
                        for _ in range(n):
                            require(tree[0] == "X", "alignment")
                            tree = tree[1]
                        return tree

                    jet = plus(((m, mul(ev(l, ((0, 1), (0, 2))+(zero,)*4+(center,)),
                                        ev(strip(r), (center, (0, 3))+(zero,)*5), order))
                                for (l, r), m in terms), order)
                    prediction = mul(mul(jet, powers(tags[1], 4, order), order),
                                     powers(tuple(q-p for p, q in zip(tags[1], tags[2])), 5, order), order)
                    prediction = tuple(2*(-1)**n*a for a in prediction)
                    actual = measure(terms)
                    require(actual == prediction and any(actual), ("two leaves", n, actual, prediction))
                    count += 1
                    ev.cache_clear()
        else:
            for core, coeff, r in ((U, -96, 3), (V, 16, 5)):
                for a, b, c in ((0, 0, 0), (1, 2, 1), (2, 1, 3)):
                    outer, inner = delta(nest("XY"), a), delta(nest("XY"), b)
                    terms = [((outer, (inner, delta(nest(w), c))), m) for w, m in core.items()]
                    actual = measure(terms)
                    predicted = (4*slopes[2]*slopes[3]*z[2]**(b+1)*z[3]**(a+1)
                                 *(-z[1])**(r-2)*z[1]**c*coeff)
                    first = 6 if core is U else 5
                    require(actual[:first+1] == (0,)*first+(predicted,),
                            ("blind", a, b, c, actual, predicted))
                    count += 1
                    ev.cache_clear()
    print("PASS: two-leaf and three-leaf missing-gap jets:", count)


if __name__ == "__main__":
    rank_certificate()
    path_check()
    gap_check()
