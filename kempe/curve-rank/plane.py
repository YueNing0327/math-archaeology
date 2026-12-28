"""Exact examples and affine-flat census for plane.md. Standard library only.

Run from the repository root: python -B kempe/curve-rank/plane.py
Coefficient order is X^d through Y^d. Matrices are flattened and doubled.
"""

from collections import Counter
from itertools import combinations
from math import gcd


def product(*polynomials):
    value = (1,)
    for polynomial in polynomials:
        result = [0] * (len(value) + len(polynomial) - 1)
        for i, a in enumerate(value):
            for j, b in enumerate(polynomial):
                result[i + j] += a * b
        value = tuple(result)
    return value


def combine(a, x, b, y):
    assert len(x) == len(y)
    return tuple(a * u + b * v for u, v in zip(x, y))


def difference(x, y):
    return combine(1, x, -1, y)


def doubled(a, b):
    """Twice the symmetrized outer product, with a direct readout check."""
    size = len(a)
    assert size == len(b)
    matrix = tuple(x * v + y * u for x, y in zip(a, b) for u, v in zip(a, b))
    readout = [0] * (2 * size - 1)
    for index, entry in enumerate(matrix):
        readout[sum(divmod(index, size))] += entry
    assert tuple(readout) == tuple(2 * c for c in product(a, b))
    return matrix


def pairings(a, b, c, d):
    return (
        doubled(product(a, b), product(c, d)),
        doubled(product(a, c), product(b, d)),
        doubled(product(a, d), product(b, c)),
    )


def line_examples():
    for degree in range(1, 6):
        zeros = (0,) * (degree - 1)
        p, q = (2, *zeros, -2), (-2, *zeros, -1)
        for numerator, denominator in ((1, 2), (1, 11), (7, 13), (50, 51)):
            a, b, c = pairings(p, q, difference(p, q), combine(denominator, p, -numerator, q))
            assert len({a, b, c}) == 3
            assert not any(combine(denominator, difference(b, a), -numerator, difference(c, a)))


def all_partitions(roots):
    degree = len(roots) // 2
    assert len(roots) == 2 * degree
    assert all(a * d != b * c for (a, b), (c, d) in combinations(roots, 2))
    points = []
    for others in combinations(range(1, len(roots)), degree - 1):
        first = {0, *others}
        a = product(*(v for i, v in enumerate(roots) if i in first))
        b = product(*(v for i, v in enumerate(roots) if i not in first))
        points.append(doubled(a, b))
    assert len(set(points)) == len(points)
    return points


def reduce_vector(vector, basis):
    for pivot, row in basis:
        if vector[pivot]:
            vector = combine(row[pivot], vector, -vector[pivot], row)
    return vector


def flats(points, dimension):
    """Sets of point indices in all spanned flats of the requested dimension."""
    result = set()
    for indices in combinations(range(len(points)), dimension + 1):
        origin = points[indices[0]]
        basis = []
        for index in indices[1:]:
            row = reduce_vector(difference(points[index], origin), basis)
            divisor = gcd(*row)
            if divisor == 0:
                break
            pivot = next(i for i, entry in enumerate(row) if entry)
            basis.append((pivot, tuple(entry // divisor for entry in row)))
        if len(basis) == dimension:
            result.add(frozenset(
                i for i, point in enumerate(points)
                if not any(reduce_vector(difference(point, origin), basis))
            ))
    return result


def relation(p, q):
    pq = product(p, q)
    return difference(doubled(pq, pq), doubled(product(p, p), product(q, q)))


def plane_example():
    roots = ((1, -2), (1, 2), (2, -1), (2, 1), (1, -3), (1, 3), (3, -1), (3, 1))
    stations = all_partitions(roots)
    assert len(stations) == 35
    first = pairings((1, 0, -4), (4, 0, -1), (1, 0, -9), (9, 0, -1))
    second = pairings((2, -5, 2), (2, 5, 2), (3, -10, 3), (3, 10, 3))
    assert first[0] == second[0]
    u = relation((1, 0, 0), (0, 0, 1))
    v = relation((1, 0, 1), (0, 1, 0))
    for triple, direction in ((first, u), (second, v)):
        assert triple[1] == combine(1, triple[0], -1225, direction)
        assert triple[2] == combine(1, triple[0], -25, direction)
    gram4 = tuple(sum(x * y for x, y in zip(a, b)) for a in (u, v) for b in (u, v))
    assert gram4 == (6, -8, -8, 36)

    # Given the fixed readout, these six entries determine a symmetric 5x5
    # matrix: each anti-diagonal has just its middle entry or pair missing.
    points = [tuple(h[5 * i + j] for i in range(5) for j in range(i + 2, 5))
              for h in stations]
    lines, planes = flats(points, 1), flats(points, 2)
    expected = {frozenset(stations.index(h) for h in triple) for triple in (first, second)}
    five = frozenset.union(*expected)
    assert len(five) == 5 and five in planes
    triples = {line for line in lines if len(line) == 3}
    assert {line for line in triples if line <= five} == expected
    assert Counter(map(len, lines)) == {2: 580, 3: 5}
    assert Counter(map(len, planes)) == {3: 6068, 4: 140, 5: 6}
    assert all(sum(line <= flat for line in triples) == 2
               for flat in planes if len(flat) == 5)
    for name, family in (("lines", lines), ("planes", planes)):
        print(name, dict(sorted(Counter(map(len, family)).items())))
    print("Five-point plane: two triples with the same endpoint; near/far = 1/49.")


if __name__ == "__main__":
    line_examples()
    plane_example()
