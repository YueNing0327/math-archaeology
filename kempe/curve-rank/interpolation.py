"""Check both interpolation filtrations in interpolation.md, using the standard library."""

from itertools import combinations, combinations_with_replacement, product
from math import comb, prod

from abstract import bilinear, flatten, splittings, twice_symmetric

PRIME = 65537


class ModularSpan:
    """Rows are evaluation vectors indexed by splittings."""

    def __init__(self):
        self.pivots = {}

    def insert(self, vector):
        row = [entry % PRIME for entry in vector]
        for j in range(len(row)):
            value = row[j]
            if not value:
                continue
            if j not in self.pivots:
                inverse = pow(value, -1, PRIME)
                self.pivots[j] = [x * inverse % PRIME for x in row[j:]]
                return True
            row[j:] = [(x - value * y) % PRIME
                       for x, y in zip(row[j:], self.pivots[j])]
        return False


def evaluation_ranks(points, d):
    count = len(points)
    span = ModularSpan()
    assert span.insert([1] * count)
    generators = []
    for column in zip(*points):
        if span.insert(column):
            generators.append([x % PRIME for x in column])
    ranks = [1, len(span.pivots)]
    # Modulo lower degrees, it suffices to multiply the last layer by the first.
    layer = generators
    for _ in range(2, d + 1):
        following = []
        for left, right in product(layer, generators):
            if len(span.pivots) == count:
                break
            vector = [x * y % PRIME for x, y in zip(left, right)]
            if span.insert(vector):
                following.append(vector)
        layer = following
        ranks.append(len(span.pivots))
    return ranks


def alternating_weight(roots, part, rest):
    sign = (-1)**sum(i > j for i in part for j in rest)
    return sign * prod(roots[j] - roots[i] for group in (part, rest)
                       for i, j in combinations(group, 2))


def check_antisymmetric_identity(x, y, twice_h):
    twice_k = [[a * d - b * c for c, d in zip(x, y)] for a, b in zip(x, y)]
    for a, b, c, e in product(range(len(x)), repeat=4):
        assert twice_k[a][b] * twice_k[c][e] == (
            twice_h[a][e] * twice_h[b][c] - twice_h[a][c] * twice_h[b][e])


def check(roots):
    d = len(roots) // 2
    ordered, unordered = [], []
    weights, tests = [], []
    for part, rest, x, y in splittings(roots):
        ordered.append(tuple(a * b for a, b in product(x, y)))
        weight = alternating_weight(roots, part, rest)
        assert alternating_weight(roots, rest, part) == (-1)**d * weight
        if 0 not in part:
            continue
        twice_h = twice_symmetric(x, y)
        check_antisymmetric_identity(x, y, twice_h)
        unordered.append(flatten(twice_h))
        if d % 2:
            weight *= sum(roots[i] for i in part) - sum(roots[i] for i in rest)
        weights.append(weight)
        tests.append([bilinear(twice_h, a, b)
                      for a, b in combinations(roots[:d], 2)])
    assert any(weights)
    # These off-diagonal readings form coordinates on the full fiber (abstract.md §5).
    for degree in range(2 * (d // 2)):
        for indices in combinations_with_replacement(range(comb(d, 2)), degree):
            assert sum(w * prod(row[i] for i in indices)
                       for w, row in zip(weights, tests)) == 0
    for symmetric, points in enumerate((ordered, unordered)):
        assert len(set(points)) == len(points) == comb(2 * d, d) // (1 + symmetric)
        ranks = evaluation_ranks(points, d)
        expected = [sum(comb(d, a)**2 + symmetric * (-1)**a * comb(d, a)
                        for a in range(j + 1)) // (1 + symmetric)
                    for j in range(d + 1)]
        assert ranks == expected, (d, symmetric, ranks, expected)
        print(f"d={d}, {'H' if symmetric else 'G'}:", ranks)


if __name__ == "__main__":
    for size in range(2, 6):
        check((-7, -6, -4, -1, 0, 1, 3, 6, 8, 12)[:2 * size])
