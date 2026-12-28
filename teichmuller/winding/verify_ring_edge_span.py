"""Exact motivic cut computations for ring-edge-span.md, through weight 12.

The two generators supply only the input MZV rows. The shuffle, stuffle,
projection to odd indecomposables, cut and bracket calculations below are
independent of their word arithmetic. This is not a test of injectivity of
the real period map. Standard library only; ordinary and -O runs agree.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import comb

import generate_ring_edge_powers as powers
import generate_ring_edge_zeta as sparse


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def encode(indices):
    """Descending sums -> Brown's positive-form words, starting on the left."""
    return tuple(bit for k in reversed(indices) for bit in (1,)+(0,)*(k-1))


def decode(word):
    indices = []
    size = 1
    for bit in reversed(word):
        if bit:
            indices.append(size)
            size = 1
        else:
            size += 1
    require(size == 1, ("leading zero", word))
    return tuple(indices)


def dual(word):
    return tuple(1-bit for bit in reversed(word))


def admissible(weight):
    for mid in product((0, 1), repeat=weight-2):
        yield (1,)+mid+(0,)


def interleavings(x, y, merge):
    """Enumerate placements, optionally sharing slots and adding their entries."""
    length = len(x)+len(y)
    for overlap in range((min(len(x), len(y)) if merge else 0)+1):
        slots = range(length-overlap)
        for left in combinations(slots, len(x)):
            mandatory = set(slots).difference(left)
            for shared in combinations(left, overlap):
                right = sorted(mandatory.union(shared))
                row = [0]*len(slots)
                for i, letter in zip(left, x):
                    row[i] = letter
                for i, letter in zip(right, y):
                    row[i] += letter
                yield tuple(row)


def add(target, word, coefficient):
    value = target.get(word, 0)+coefficient
    if value:
        target[word] = value
    else:
        target.pop(word, None)


def reduce_row(row, pivots):
    result = {}
    for word, value in row.items():
        add(result, word, Q(value))
    for w in sorted(pivots, reverse=True):
        if w in result:
            factor = -result[w]
            for word, value in pivots[w].items():
                add(result, word, factor*value)
    return result


def insert(row, pivots):
    reduced = reduce_row(row, pivots)
    if reduced:
        pivot = max(reduced)
        pivots[pivot] = {w: v/reduced[pivot] for w, v in reduced.items()}


def relations(weight, modulo_products):
    """With or without quotienting by positive-weight products.

    Only convergent inputs. Leading 1 indices in divergent stuffles are
    never needed. The two modes are different linear systems.
    """
    pivots = {}
    for w in admissible(weight):
        require(encode(decode(w)) == w, ("word convention", w))
        if w < dual(w):
            insert({w: 1, dual(w): -1}, pivots)
    for a in range(2, weight//2+1):
        for x in admissible(a):
            for y in admissible(weight-a):
                if 2*a == weight and x > y:
                    continue
                shuffled = Counter(interleavings(x, y, False))
                stuffed = Counter(encode(v) for v in
                                  interleavings(decode(x), decode(y), True))
                if modulo_products:
                    insert(shuffled, pivots)
                    insert(stuffed, pivots)
                else:
                    shuffled.subtract(stuffed)
                    insert(shuffled, pivots)
    return pivots


@cache
def primitive_table(k):
    """c_k(zeta(k))=1; only k=3,5,7,9 are used."""
    require(k in (3, 5, 7, 9), ("unsupported projection", k))
    pivots = relations(k, True)
    single = encode((k,))
    require(set(admissible(k)).difference(pivots) == {single}, ("corank", k))
    values = {single: Q(1)}
    for pivot in sorted(pivots):
        values[pivot] = -sum((c*values[w] for w, c in pivots[pivot].items()
                              if w != pivot), Q(0))
    print(f"primitive weight {k}: rank {len(pivots)}/{len(values)}")
    return values


@cache
def projection(w):
    if not any(w) or all(w):
        return Q(0)
    if w[0] == 1 and w[-1] == 0:
        return primitive_table(len(w))[w]
    # Shuffle off a leading 0 or a trailing 1. The one-letter integral
    # vanishes. The multiplicity of the original word must be retained.
    x, bit = (w[1:], (0,)) if not w[0] else (w[:-1], (1,))
    terms = Counter(interleavings(x, bit, False))
    multiplicity = terms.pop(w)
    return -sum(v*projection(t) for t, v in terms.items())/multiplicity


@cache
def derivative(word, r):
    """Brown, Depth-graded motivic MZVs, (3.3); omega_1=dt/(1-t)."""
    series = (0,)+word+(1,)
    terms = {}
    for start in range(len(word)-r+1):
        a, b = series[start], series[start+r+1]
        if a == b:
            continue
        segment = word[start:start+r]
        coefficient = projection(segment) if not a else -projection(segment[::-1])
        # Reverse path has sign (-1)^r, negative for every r used here.
        add(terms, word[:start]+word[start+r:], coefficient)
    return tuple(terms.items())


@cache
def compose(word, operators):
    """Operators are written in composition order: rightmost acts first."""
    if not operators:
        return Q(int(not word))
    return sum((factor*compose(remnant, operators[:-1])
                for remnant, factor in derivative(word, operators[-1])), Q(0))


def bracket(i, j):
    return {(i, j): 1, (j, i): -1}


TESTS = {
    8: (bracket(3, 5),),
    10: (bracket(3, 7),),
    11: ({(3, 3, 5): 1, (3, 5, 3): -2, (5, 3, 3): 1},),
    12: (bracket(3, 9), bracket(5, 7)),
}


@cache
def scores(word):
    return tuple(sum(m*compose(word, sequence) for sequence, m in test.items())
                 for test in TESTS[len(word)])


def evaluate(row, weight):
    result = [Q(0)]*len(TESTS[weight])
    for indices, coefficient in row.items():
        if sum(indices) != weight:
            continue
        for j, value in enumerate(scores(encode(indices))):
            result[j] += coefficient*value
    return tuple(result)


def calibration():
    for k in (3, 5, 7, 9):
        primitive_table(k)
        # Endpoint regularization and Brown's single-1 binomial identity.
        for j in range(k):
            word = (0,)*j+(1,)+(0,)*(k-1-j)
            require(projection(word) == (-1)**j*comb(k-1, j), ("regularization", word))
    for p, value in [((5,), 1), ((4, 1), 2), ((3, 2), -Q(11, 2)), ((2, 3), Q(9, 2))]:
        require(projection(encode(p)) == value, ("projection", p))
    # Brown's increasing (3,5) and (3,7) correspond to descending (5,3), (7,3).
    for j, expected in ((5, -5), (7, -14)):
        w = encode((j, 3))
        require(not derivative(w, 3), ("first cut", w))
        require(dict(derivative(w, j)) == {encode((3,)): expected}, ("second cut", w))
        require(scores(w) == (expected,), ("bracket sign", w))
    require(dict(derivative(encode((3, 2)), 3)) == {encode((2,)): 3},
            "weight-five sign")


def weight_eight_basis():
    """Independent check with ordinary convergent double shuffles and duality.

    Formal labels (-1,),...,(-4,) stand for z2^4, z2*z3^2, z3*z5, z(5,3).
    They sort below all binary words and therefore survive elimination.
    """
    pivots = relations(8, False)
    require(len(pivots) == 60, "weight-eight rank")
    for j, factors in enumerate((((2,),)*4, ((2,), (3,), (3,)),
                                 ((3,), (5,)), ((5, 3),)), 1):
        expansion = {(): 1}
        for index in factors:
            updated = Counter()
            for indices, v in expansion.items():
                for word in interleavings(indices, index, True):
                    updated[word] += v
            expansion = updated
        row = {encode(word): v for word, v in expansion.items()}
        row[(-j,)] = -1
        insert(row, pivots)
    require(set(pivots) == set(admissible(8)), "complete basis")
    for word in admissible(8):
        coordinates = reduce_row({word: 1}, pivots)
        require(scores(word) == (-5*coordinates.get((-4,), 0),),
                ("all 64 coordinates vs cuts", word))
    return pivots


def coordinates(row, pivots):
    linear = {encode(w): v for w, v in row.items() if sum(w) == 8}
    reduced = reduce_row(linear, pivots)
    return tuple(reduced.get((-j,), Q(0)) for j in range(1, 5))


def depth_test():
    counts = Counter()
    for weight in TESTS:
        for word in admissible(weight):
            value = scores(word)
            require(value == scores(dual(word)), ("duality", word))
            if weight == 12:
                delta = value[0]-3*value[1]
                if delta:
                    counts[sum(word)] += 1
                require(sum(word) >= 4 or delta == 0, ("depth", word))
    reference = scores(encode((4, 2, 4, 2)))
    require(reference == (Q(691, 9), 0), "depth-four normalization")
    require(counts == {4: 90, 5: 193, 6: 237, 7: 193, 8: 90}, "depth profile")
    print("weight 12: 1024 words; nonzero Delta by depth", dict(sorted(counts.items())))


def dimensions():
    upper = [1, 0, 1]
    for w in range(3, 13):
        upper.append(upper[w-2]+upper[w-3])
    counts = [1]+[0]*12
    for generator in (2, 3, 5, 7, 9, 11, 8, 10, 11, 12, 12):
        for j in range(generator, 13):
            counts[j] += counts[j-generator]
    require(counts == upper, "graded dimensions")
    print("weights 0..12:", counts)


def show(row):
    return ", ".join(map(str, row))


def main():
    calibration()
    pivots = weight_eight_basis()
    depth_test()
    dimensions()
    print("Generating exact source rows, including generator self-checks...", flush=True)
    # Only C_7 is needed for the independent sparse check. powers.generate
    # calls the full sparse recurrence through C_11 and verifies it as well.
    c = sparse.generate(7)
    print(sparse.self_check(c))
    a, b = powers.generate(12, check=True)
    for name, row, expected in [
        ("C_7", c[7], Q(79605, 512)),
        ("a_8", a[8], Q(399850, 2187)),
        ("b_8", b[8], -Q(5206345, 6561)),
    ]:
        coords = coordinates(row, pivots)
        require(evaluate(row, 8) == (expected,) and -5*coords[3] == expected, name)
        print(name, "weight 8 [z2^4, z2*z3^2, z3*z5, z(5,3)]:", show(coords))

    expected_a = {8: (Q(399850, 2187),), 10: (Q(1686910535, 157464),),
                  11: (-Q(116158787305, 5038848),),
                  12: (Q(970224463471, 944784), -Q(39508620007, 629856))}
    expected_b = {8: (-Q(5206345, 6561),), 10: (-Q(7828983775, 157464),),
                  11: (Q(87792411415, 708588),),
                  12: (-Q(42855973240631, 8503056), Q(5959410749821, 17006112))}
    for k in (8, 10, 11, 12):
        av, bv = evaluate(a[k], k), evaluate(b[k], k)
        require((av, bv) == (expected_a[k], expected_b[k]), ("brackets", k))
        print(k, "a:", show(av), "b:", show(bv))
    det = av[0]*bv[1]-av[1]*bv[0]
    require(det == Q(43901563247852367410965, 1004193907488), "weight-12 determinant")
    print("weight-12 determinant:", det)
    for name, pair in (("a_12", av), ("b_12", bv)):
        delta = pair[0]-3*pair[1]
        require(delta != 0, ("depth obstruction", name))
        print(name, "Delta:", delta)
    print("PASS: exact motivic detectors and dimension counts, not real independence.")


if __name__ == "__main__":
    main()
