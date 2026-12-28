"""Full-depth component: two observation bounds, with independent small tests.

The exact low-budget formula is for the enlarged space only.  No motivic rank
is inferred from solving its weaker equations. See ring-edge-full-window.md.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb, gcd, log, pi, sqrt


@cache
def mobius_divisors(number):
    factors = {1: 1}
    divisor = 2
    while divisor * divisor <= number:
        if number % divisor == 0:
            factors.update({index * divisor: -sign for index, sign in factors.items()})
            while number % divisor == 0:
                number //= divisor
        divisor += 1
    if number > 1:
        factors.update({index * number: -sign for index, sign in factors.items()})
    return tuple(factors.items())


def words(length, degree, sites):
    if degree == sites == 0:
        return 1
    if not 1 <= sites <= min(length, degree):
        return 0
    return comb(length, sites) * comb(degree - 1, sites - 1)


def exact_divide(numerator, denominator):
    if numerator % denominator or numerator < 0:
        raise ArithmeticError((numerator, denominator))
    return numerator // denominator


def cyclic_lie(length, degree, sites):
    """V tensor Lie_(n-1) minus Lie_n, by multigraded Witt inversion.

    The first letter has exponent zero in the first contribution, positive
    in the second. In the latter sum the degree of the tail ranges from zero
    to floor((degree-1)/repeat); the hockey-stick identity sums its choices.
    """
    if degree < 0 or sites < 0 or sites > min(length, degree):
        return 0
    tail = length - 1
    total = sum(sign * words(tail // repeat, degree // repeat, sites // repeat)
                for repeat, sign in mobius_divisors(gcd(tail, degree, sites)))
    if degree and sites:
        total += sum(sign * comb(tail // repeat, (sites - 1) // repeat)
                     * comb((degree - 1) // repeat, (sites - 1) // repeat)
                     for repeat, sign in mobius_divisors(gcd(tail, sites - 1)))
    full = sum(sign * words(length // repeat, degree // repeat, sites // repeat)
               for repeat, sign in mobius_divisors(gcd(length, degree, sites)))
    return exact_divide(total, tail) - exact_divide(full, length)


def new_observations(length, degree, sites):
    if not 1 <= sites <= (length - 1) // 2:
        raise ValueError("formula requires 1 <= sites <= (length-1)/2")
    return (cyclic_lie(length, degree, sites)
            - cyclic_lie(length, degree - 1, sites - 1))


def minimum_degree(length, blanks):
    quotient, remainder = divmod(length, blanks)
    return blanks * quotient * (quotient - 1) // 2 + remainder * quotient


def sufficient_sites(length, degree):
    low, high = 1, length
    while low < high:
        middle = (low + high) // 2
        if minimum_degree(length, middle) > degree:
            low = middle + 1
        else:
            high = middle
    return length - low


def dimension_lower(depth, offset, minimum_markers=0):
    """Free Lie on X,Y,E: X and Y have depth 1, E depth 4."""
    total = 0
    for markers in range(minimum_markers, (depth - offset) // 4 + 1):
        length = depth - 3 * markers
        count = sum(sign * comb(length // repeat, markers // repeat)
                    * comb((length - markers) // repeat, offset // repeat)
                    for repeat, sign in mobius_divisors(gcd(length, offset, markers)))
        total += exact_divide(count, length)
    return total


def compositions(length, total):
    if length == 1:
        yield (total,)
    else:
        for first in range(total + 1):
            for tail in compositions(length - 1, total - first):
                yield (first,) + tail


def canonical(sequence):
    return min(sequence[i:] + sequence[:i] for i in range(len(sequence)))


def support(sequence):
    return len(sequence) - sequence.count(0)


def insert_row(pivots, row):
    """Sparse elimination over Q, keeping primitive integer rows."""
    while row:
        leading = max(row)
        if leading not in pivots:
            pivots[leading] = row
            return
        basis = pivots[leading]
        left, right = basis[leading], row[leading]
        row = {key: value for key in row.keys() | basis.keys()
               if (value := left * row.get(key, 0) - right * basis.get(key, 0))}
        common = gcd(*row.values())
        if common > 1:
            row = {key: value // common for key, value in row.items()}


@cache
def interleavings(length):
    by_size = []
    for size in range(1, length // 2 + 1):
        orders = []
        for group in combinations(range(length), size):
            first = iter(range(1, size + 1))
            second = iter(range(size + 1, length + 1))
            orders.append(tuple(next(first) if i in group else next(second)
                                for i in range(length)))
        by_size.append(orders)
    return by_size


def direct_tests(length, degree):
    """Direct equations on cyclic orbits: no Witt formula in the elimination."""
    orbit = {word: canonical(word) for word in compositions(length, degree)}
    columns = sorted(set(orbit.values()), key=lambda word: (support(word), word))
    indices = {word: index for index, word in enumerate(columns)}
    address = {word: indices[image] for word, image in orbit.items()}

    def histogram(pivots):
        return Counter(support(word) for index, word in enumerate(columns)
                       if index not in pivots)

    def primitive_constraints(pivots, fix_zero):
        for word in orbit:
            if fix_zero and word[0]:
                continue
            for orders in interleavings(length - 1):
                row = Counter(address[(word[0],) + tuple(word[i] for i in order)]
                              for order in orders)
                insert_row(pivots, row)

    pivots = {}
    primitive_constraints(pivots, False)
    actual = histogram(pivots)
    for sites in range(1, min(length, degree) + 1):
        predicted = cyclic_lie(length, degree, sites)
        if predicted != actual[sites]:
            raise ArithmeticError(("cyclic", length, degree, sites, predicted, actual))

    pivots = {}
    primitive_constraints(pivots, True)
    for reduced in compositions(length, degree - 1):
        if reduced == canonical(reduced):
            row = Counter()
            for position, exponent in enumerate(reduced):
                word = reduced[:position] + (exponent + 1,) + reduced[position + 1:]
                row[address[word]] += exponent + 1
            insert_row(pivots, row)
    actual = histogram(pivots)
    for sites in range(1, (length - 1) // 2 + 1):
        predicted = new_observations(length, degree, sites)
        if predicted != actual[sites]:
            raise ArithmeticError(("translated", length, degree, sites, predicted, actual))
    if max(actual, default=0) > sufficient_sites(length, degree):
        raise ArithmeticError(("high", length, degree, actual))


def formal_example():
    """Check the 10-letter Lie seed and the missing shuffle at k=0."""
    contributions = Counter()
    choices = set()
    for bits in product((0, 1), repeat=9):
        word = list(map(int, "0012343124"))
        letters = [word.pop(-side) for side in bits] + word
        first, second = letters[:3] + letters[8:], letters[3:8]
        if len(set(first)) == len(set(second)) == 5:
            inversions = sum(a > b for group in (first, second)
                             for i, a in enumerate(group) for b in group[i+1:])
            contributions[bits[:3]] += (-1)**(inversions + sum(bits))
            choices.add(bits)
    prefixes = [(0, 1, 1), (1, 0, 1), (1, 1, 0)]
    if (choices != {p + (0,)*5 + (b,) for p in prefixes for b in (0, 1)}
            or [contributions[p] for p in prefixes] != [-2, 2, -2]):
        raise ArithmeticError((choices, contributions))

    def seed(x, y, z):
        return (x-y)*(y-z)*(z-x)*((x-y)**2-(z-y)**2)

    def cyclic_square(values):
        return sum(seed(*rotation[:3]) * seed(*rotation[3:]) for rotation in
                   (values[i:] + values[:i] for i in range(6)))

    values = (0, 1, 3, 0, 2)
    readings = [cyclic_square(values[:i+1]+values[i:]) for i in range(5)]
    if readings != [0, -360, -1080, 0, 360]:
        raise ArithmeticError(readings)
    for k in range(100):
        if sufficient_sites(20*k + 6, 40*k + 10) != 16*k + 4:
            raise ArithmeticError(k)
    print("Lie seed coefficient:", sum(contributions.values()),
          "missing binary shuffle:", sum(readings))


def tests():
    cases = [(length, degree) for length in range(3, 8) for degree in (2, 4, 6)]
    cases.extend([(4, 9), (5, 8), (6, 7), (7, 7), (8, 5), (6, 10), (7, 8), (8, 6)])
    for length, degree in cases:
        direct_tests(length, degree)
    if dimension_lower(100, 0) != 992299992910 or dimension_lower(15, 2) != 156:
        raise ArithmeticError("free Lie lower bound")
    # Independent cost calculation: insert variables in available classes,
    # one at a time. Adding to a class of size s costs s.
    for length in range(2, 50):
        for blanks in range(1, length + 1):
            classes = [0] * blanks
            cost = 0
            for _ in range(length):
                smallest = min(classes)
                cost += smallest
                classes[classes.index(smallest)] += 1
            if cost != minimum_degree(length, blanks):
                raise ArithmeticError((length, blanks))
    print("Direct rational cyclic/shuffle/translation systems checked:", len(cases))
    formal_example()


def scales():
    rho = 0.72
    for _ in range(6):
        rho -= (rho + rho**4 - 1) / (1 + 4 * rho**3)

    def entropy(x):
        return -x * log(x) - (1-x) * log(1-x)

    low, high = 0, 0.5
    for _ in range(60):
        c = (low + high) / 2
        if entropy(c) + 2 * entropy(c/2) < -log(rho):
            low = c
        else:
            high = c
    ratio = c**2 / ((1-c) * (2-c))
    loss = c**2 / (2 * (1-c))
    constant = (1-loss) / (1-ratio) / (4 * pi * (1-c)**1.5 * sqrt(1-c/2))
    return c, -log(ratio), constant


def report(depth, offset, sites):
    length, degree = depth + 1, 2 * depth + 2 * offset
    lower = dimension_lower(depth, offset)
    hidden = dimension_lower(depth, offset, sites)
    bound = sum(new_observations(length, degree, a) for a in range(1, sites + 1))
    raw = sum(words(length, degree, a) for a in range(1, sites + 1))
    print("depth, offset, budget:", depth, offset, sites)
    print("raw bound:", raw, "new bound:", bound, "dimension lower:", lower)
    print("invisible lower:", hidden)
    print("ratio upper:", bound/max(lower, bound+hidden) if lower+bound else "n/a")
    print("100% sufficient budget:", sufficient_sites(length, degree))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int)
    parser.add_argument("--offset", type=int, default=0)
    parser.add_argument("--sites", type=int)
    options = parser.parse_args()
    tests()
    threshold, derivative, constant = scales()
    print("critical fraction, tangent, constant:", threshold, derivative, constant)
    if options.depth is None:
        for example in ((100, 0, 4), (100, 0, 5), (1000, 0, 35), (1000, 2, 37)):
            report(*example)
    else:
        if options.depth < 2 or options.offset < 0:
            parser.error("require depth >= 2 and offset >= 0")
        budget = int(threshold * options.depth) if options.sites is None else options.sites
        if not 0 <= 2 * budget <= options.depth:
            parser.error("require 0 <= 2*sites <= depth")
        report(options.depth, options.offset, budget)
