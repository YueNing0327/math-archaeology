"""Integer checks on split Segre sections; run with python -B kempe/curve-rank/segres.py.

For two separately chosen integer row configurations a,b, enumerate the points
x_S y_T^t by signed maximal minors. No floating-point or modular rank tests.
The vanishing tests use ALL critical bidegree (m-1,n-1) monomials, not samples.
"""
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, lcm, prod
from random import Random


def determinant(rows):
    if not rows:
        return 1
    return sum((-1)**i * value *
               determinant(tuple(row[:i] + row[i+1:] for row in rows[1:]))
               for i, value in enumerate(rows[0]))


def maximal_minors(rows):
    return {indices: determinant(tuple(rows[i] for i in indices))
            for indices in combinations(range(len(rows)), len(rows[0]))}


def independent_rows(count, width, seed):
    """An integer fixture, certified by every maximal minor, not a moment curve."""
    rng = Random(seed)
    while True:
        rows = tuple(tuple(rng.randint(-9, 9) for _ in range(width))
                     for _ in range(count))
        if all(maximal_minors(rows).values()):
            return rows


def ratio_signature(rows):
    """Cross-ratios of four rows modulo width-2 others, up to permutation.

    Use all orderings via the six possible cross-ratio transforms. This set is
    invariant under simultaneous changes of basis, row scalings and relabelling.
    """
    minors = maximal_minors(rows)
    indices = range(len(rows))
    values = set()
    for fixed in combinations(indices, len(rows[0]) - 2):
        def minor(i, j):
            # Take fixed rows first, followed by i,j, tracking permutation signs.
            order = fixed + (i, j)
            flips = sum(x > y for x, y in combinations(order, 2))
            return (-1)**flips * minors[tuple(sorted(order))]

        remaining = [i for i in indices if i not in fixed]
        for i, j, k, l in combinations(remaining, 4):
            p = minor(i, j) * minor(k, l)
            q = minor(i, k) * minor(j, l)
            for x, y in ((p, q), (q - p, q), (p, p - q)):
                for u, v in ((x, y), (y, x)):
                    assert v
                    scale = gcd(u, v) * (1 if v > 0 else -1)
                    values.add((u // scale, v // scale))
    return values


def cofactor_column(rows, part):
    """Use a(x_S)=det(a_S,a): expand in the last row, keeping signs and scales."""
    return tuple((-1)**(len(part) + j) *
                 determinant(tuple(rows[i][:j] + rows[i][j+1:] for i in part))
                 for j in range(len(rows[0])))


def dot(row, x):
    return sum(a * b for a, b in zip(row, x))


def nodes(a, b):
    n, m = len(a[0]) - 1, len(b[0]) - 1
    indices = range(n + m)
    assert len(a) == len(b) == len(indices)
    for part in combinations(indices, n):
        rest = tuple(i for i in indices if i not in part)
        x, y = cofactor_column(a, part), cofactor_column(b, rest)
        left = tuple(dot(row, x) for row in a)
        right = tuple(dot(row, y) for row in b)
        assert all((left[i] == 0) == (i in part) for i in indices)
        assert all((right[i] == 0) == (i in rest) for i in indices)
        yield part, rest, x, y, left, right


def monomial_columns(points, p, q):
    """Each column evaluates one bidegree (p,q) monomial at every point."""
    xs = list(zip(*(point[2] for point in points)))
    ys = list(zip(*(point[3] for point in points)))

    def products(columns, degree):
        if degree == 0:
            return [(1,) * len(points)]
        return [tuple(prod(values) for values in zip(*factors))
                for factors in combinations_with_replacement(columns, degree)]

    for x, y in product(products(xs, p), products(ys, q)):
        yield tuple(a * b for a, b in zip(x, y))


def rank(vectors, limit=None):
    """Exact rank over Q (and hence C), optionally stopping at a target value."""
    pivots = {}
    for row in vectors:
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in pivots:
                pivots[j] = row
                if len(pivots) == limit:
                    return limit
                break
            prior = pivots[j]
            row = [prior[j] * x - row[j] * y for x, y in zip(row, prior)]
            divisor = gcd(*row)
            if not divisor:
                break
            row = [x // divisor for x in row]
    return len(pivots)


def check_cancellation(points, n, m):
    """At critical bidegree, clear a common denominator and verify all moments."""
    p, q = m - 1, n - 1
    signed_denominators = []
    for part, rest, _, _, left, right in points:
        epsilon = (-1)**sum(i > t for i in part for t in rest)
        denominator = prod(left[t] for t in rest) * prod(right[i] for i in part)
        signed_denominators.append(epsilon * denominator)
    scale = lcm(*signed_denominators)
    weights = [scale // d for d in signed_denominators]
    assert all(weights)
    columns = list(monomial_columns(points, p, q))
    assert len(columns) == comb(n + p, p) * comb(m + q, q)
    assert all(dot(weights, column) == 0 for column in columns)
    print(f"  (p,q)=({p},{q}): {len(columns)} exact moments vanish")


def check_sharp_products(points, n, m):
    """All disjoint index sets, including products with an empty factor."""
    indices = range(n + m)
    count = 0
    for p, q in product(range(m + 1), range(n + 1)):
        expected = comb(n + m - p - q, n - q)
        isolated = set()
        for first in combinations(indices, p):
            other = [i for i in indices if i not in first]
            for second in combinations(other, q):
                values = [prod(left[i] for i in first) * prod(right[j] for j in second)
                          for _, _, _, _, left, right in points]
                support = [i for i, value in enumerate(values) if value]
                assert len(support) == expected
                if expected == 1:
                    isolated.update(support)
                count += 1
        if p == m or q == n:
            assert len(isolated) == len(points)
    print(f"  {count} sharp products across {(m+1)*(n+1)} bidegrees")


def expected_rank(n, m, p, q):
    length = n - q + p
    return sum(comb(length, n - q + i) * comb(n + m - length, q - i)
               for i in range(q + 1))


def check_ranks(points, n, m):
    """Certify all interior ranks by independent columns and the tested weights.

    Complementary bidegrees pair to zero by check_cancellation. Their ranks
    therefore sum to at most the point count. For each of the two, we find
    enough independent monomials to give the claimed lower bound. Boundary
    ranks equal the point count: check_sharp_products already isolates each node.
    """
    size = len(points)
    for p, q in product(range(m + 1), range(n + 1)):
        target = expected_rank(n, m, p, q)
        if p == m or q == n:
            assert target == size
        else:
            assert target + expected_rank(n, m, m - 1 - p, n - 1 - q) == size
            columns = list(monomial_columns(points, p, q))
            # Avoid examining a long initial run of columns sharing one factor.
            Random(4201).shuffle(columns)
            assert rank(columns, limit=target) == target
    assert expected_rank(n, m, m - 1, n - 1) == size - 1
    print(f"  certified all ranks; critical rank {size - 1}, one full-support relation")


def check_minimum(points, n, m, p, q):
    """A word supported on D-1 chosen rows exists iff dropping them lowers rank."""
    expected = comb(n + m - p - q, n - q)
    rows = list(zip(*monomial_columns(points, p, q)))
    original = rank(rows)
    assert original == expected_rank(n, m, p, q)
    count = 0
    for dropped in combinations(range(len(rows)), expected - 1):
        assert rank(row for i, row in enumerate(rows) if i not in dropped) == original
        count += 1
    assert count == comb(len(points), expected - 1)
    if p == q == 1:
        print(f"  (p,q)=(1,1): {count} deletion tests, exact minimum support {expected}")
    return count


def check(n, m):
    a = independent_rows(n + m, n + 1, 101*n + 7*m)
    b = independent_rows(n + m, m + 1, 503*m + 17*n)
    if n == m:
        assert all(rank([row, other]) == 2 for row in a for other in b)
        if n >= 3:
            # For n=m=2 there are only four points in P^2: all frames
            # are projectively equivalent. Larger fixtures have genuine moduli.
            assert ratio_signature(a) != ratio_signature(b)
    points = list(nodes(a, b))
    assert len(points) == comb(n + m, n)
    print(f"n={n}, m={m}: {len(points)} points; both row sets in general position")
    check_sharp_products(points, n, m)
    check_cancellation(points, n, m)
    check_ranks(points, n, m)
    if len(points) <= 10:
        tests = sum(check_minimum(points, n, m, p, q)
                    for p in range(m + 1) for q in range(n + 1))
        print(f"  verified every minimum by {tests} deletion tests in total")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled, without -O.")
    for dimensions in product(range(1, 5), repeat=2):
        check(*dimensions)
