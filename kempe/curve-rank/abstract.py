"""Exact small examples for abstract.md (standard library, Python 3.10+)."""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb, gcd, prod


def integer_rank(rows):
    """Fraction-free row echelon form; divide by the content after each pivot."""
    pivots = {}
    for row in rows:
        row = list(row)
        for index in range(len(row)):
            if not row[index]:
                continue
            if index not in pivots:
                pivots[index] = row
                break
            pivot = pivots[index]
            a, b = row[index], pivot[index]
            tail = [b * x - a * y for x, y in zip(row[index:], pivot[index:])]
            content = gcd(*tail) or 1
            row[index:] = [z // content for z in tail]
    return len(pivots)


def affine_dimension(points):
    return integer_rank([1, *point] for point in points) - 1


def coefficients(roots):
    """Coefficients of the monic product in increasing order."""
    result = [1]
    for a in roots:
        result = [x - a * y for x, y in zip([0] + result, result + [0])]
    return result


def splittings(roots):
    """Yield both orders. Each of the two index tuples is sorted."""
    assert len(set(roots)) == len(roots) and len(roots) % 2 == 0
    indices = range(len(roots))
    for part in combinations(indices, len(roots) // 2):
        rest = tuple(i for i in indices if i not in part)
        x, y = (coefficients(roots[i] for i in group) for group in (part, rest))
        yield part, rest, x, y


def twice_symmetric(x, y):
    return [[a * d + b * c for c, d in zip(x, y)] for a, b in zip(x, y)]


def flatten(matrix):
    return tuple(entry for row in matrix for entry in row)


def bilinear(matrix, a, b):
    return sum(x * a**i * b**j for i, row in enumerate(matrix)
               for j, x in enumerate(row))


def check_diagonal(k, r):
    nodes = range(k + r)
    points = []
    for support in combinations(nodes, r):
        point = tuple(Fraction(1, prod(i - j for j in support if i != j))
                      if i in support else Fraction() for i in nodes)
        assert sum(x != 0 for x in point) == r
        assert all(sum(i**j * x for i, x in enumerate(point)) == (j == r - 1)
                   for j in range(r))
        if r == 2:
            assert min(point) < 0 < max(point)
        points.append(point)
    assert len(set(points)) == comb(k + r, r)
    # Clear the row denominators, including the constant coordinate.
    rows = []
    for point in points:
        denominator = prod(x.denominator for x in point)
        rows.append([denominator, *(int(x * denominator) for x in point)])
    assert integer_rank(rows) == k + 1
    return len(points)


def check_binary(roots):
    d = len(roots) // 2
    twice_target = [2 * x for x in coefficients(roots)]
    points, same_pair, even = [], [], []
    for part, rest, x, y in splittings(roots):
        if 0 not in part:
            continue
        matrix = twice_symmetric(x, y)
        assert integer_rank(matrix) == 2
        target = [0] * (2 * d + 1)
        for i, row in enumerate(matrix):
            for j, value in enumerate(row):
                target[i + j] += value
        assert target == twice_target
        vector = flatten(matrix)
        points.append(vector)
        same = not bilinear(matrix, roots[0], roots[1])
        assert same == (1 in part)
        if same:
            same_pair.append(vector)
        if all(not x for i, row in enumerate(matrix)
               for j, x in enumerate(row) if (i + j) % 2):
            even.append(vector)
    assert len(set(points)) == len(points) == comb(2 * d, d) // 2
    assert affine_dimension(points) == comb(d, 2)
    print(f"d={d}: {len(points)} points, affine dimension {comb(d, 2)}")
    if d == 4:
        assert (len(same_pair), affine_dimension(same_pair)) == (15, 5)
        assert (len(even), affine_dimension(even)) == (11, 4)
        print("  same pair: 15 in dimension 5; even: 11 in dimension 4")

def minor_three(matrix, rows, columns):
    a, b, c = rows
    i, j, k = columns
    return sum(matrix[a][x] * (matrix[b][y] * matrix[c][z]
                              - matrix[b][z] * matrix[c][y])
               for x, y, z in ((i, j, k), (j, k, i), (k, i, j)))


def octic_directions():
    # A basis of the octic kernel: (t-u)^2 times the symmetric bidegree (2,2) basis.
    directions = []
    for a, b in combinations_with_replacement(range(3), 2):
        matrix = [[0] * 5 for _ in range(5)]
        for i, j in {(a, b), (b, a)}:
            matrix[i + 2][j] += 1
            matrix[i + 1][j + 1] -= 2
            matrix[i][j + 2] += 1
        directions.append(matrix)
    assert integer_rank(map(flatten, directions)) == 6
    return directions


def cubic_test(k):
    directions = octic_directions()
    triples = list(combinations(range(5), 3))
    rows = []
    for indices in combinations_with_replacement(range(k), 3):
        matrix = [[sum(directions[h][i][j] for h in indices)
                   for j in range(5)] for i in range(5)]
        rows.append([minor_three(matrix, r, c) for r in triples for c in triples])
    rank = integer_rank(rows)
    assert rank == (comb(k + 2, 3) if k <= 5 else 50)
    print(f"k={k}: cubic evaluation rank {rank}/{comb(k + 2, 3)}")


def graded_test():
    """Both branches of abstract-six.md: the octic and a rank-four block system."""
    directions = octic_directions()
    # The cubic coefficients are obtained by exact polarized differences.
    triples = list(combinations_with_replacement(range(6), 3))
    indices = list(combinations(range(5), 3))
    rows = []
    for monomial in triples:
        row = [0] * len(indices)**2
        for size in (1, 2, 3):
            for chosen in combinations(monomial, size):
                matrix = [[sum(directions[h][i][j] for h in chosen)
                           for j in range(5)] for i in range(5)]
                values = [minor_three(matrix, r, c) for r in indices for c in indices]
                row = [x + (-1)**(3 - size) * y for x, y in zip(row, values)]
        # Every repeated variable contributes the factorial of its multiplicity.
        divisor = {1: 6, 2: 2, 3: 1}[len(set(monomial))]
        assert all(x % divisor == 0 for x in row)
        rows.append([x // divisor for x in row])
    cubics = [dict((monomial, value) for monomial, value in zip(triples, column)
                   if value) for column in zip(*rows)]
    for degree in range(3, 6):
        positions = {key: i for i, key in enumerate(
            combinations_with_replacement(range(6), degree))}

        def relations():
            for relation in cubics:
                for multiplier in combinations_with_replacement(range(6), degree - 3):
                    row = [0] * len(positions)
                    for key, value in relation.items():
                        row[positions[tuple(sorted(key + multiplier))]] = value
                    yield row

        defect = len(positions) - integer_rank(relations())
        assert defect == {3: 6, 4: 1, 5: 0}[degree]
        print(f"octic h_{degree}={defect}")
    # The minors of the shifted two-row matrix span every quadratic.
    pairs = list(combinations(range(7), 2))
    rows = []
    for indices in combinations_with_replacement(range(6), 2):
        x = [indices.count(i) for i in range(6)]
        first, second = x + [0], [0] + x
        rows.append([first[i] * second[j] - first[j] * second[i] for i, j in pairs])
    assert integer_rank(rows) == 21
    print("rank-four block example: 21/21 quadratics from two-row minors")


if __name__ == "__main__":
    for r in range(1, 5):
        print(f"diagonal r={r}:", [check_diagonal(k, r) for k in range(1, 6)])
    for d in (2, 3, 4):
        check_binary(tuple(range(-d, 0)) + tuple(range(1, d + 1)))
    for k in range(1, 7):
        cubic_test(k)
    graded_test()
