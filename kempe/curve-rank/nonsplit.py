"""Non-split sections of Segre(P^2 x P^m), m=2,3. Exact integer tests.

    python -B kempe/curve-rank/nonsplit.py

All ranks computed over Q, hence also valid over C. The cubic tests are
independent of solving the displayed equations by substitution.
"""
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, lcm, prod

if __package__:
    from .segres import determinant, dot, expected_rank, rank
else:
    from segres import determinant, dot, expected_rank, rank


def units(n):
    return [tuple(int(i == j) for j in range(n)) for i in range(n)]


def outer(x, y):
    return tuple(a*b for a in x for b in y)


def equation(width, *terms):
    row = [0]*(3*width)
    for i, j, value in terms:
        row[i*width+j] += value
    return tuple(row)


def six():
    A = ((1, 1, 1), (1, 2, 3), (1, 3, 2))
    assert determinant(A) == -3
    assert all(A[i][j]*A[k][l] != A[i][l]*A[k][j]
               for i, k in combinations(range(3), 2) for j, l in combinations(range(3), 2))
    assert determinant([[6//x for x in row] for row in A]) == -42
    eqs = [equation(3, (i, j, 1), (0, 0, A[i][j]),
                    (0, j, -A[i][j]), (i, 0, -A[i][j]))
           for i, j in product((1, 2), repeat=2)]
    points = list(zip(units(3), [tuple(-x for x in row) for row in A]))
    points.extend(zip(zip(*A), units(3)))
    return points, eqs, [1]*6


def ten(nodes):
    """Nine finite parameters and one point over [0:1:0]."""
    assert len(set(nodes)) == len(nodes) == 9 and sum(nodes)
    p = [1]
    for t in nodes:
        p = [a-t*b for a, b in zip([0]+p, p+[0])]
    c = p[8]
    assert p[9] == 1 and c == -sum(nodes)
    eqs = [
        equation(4, (0, 1, 1), (1, 0, -1)),
        equation(4, (0, 2, 1), (2, 0, -1), (1, 1, -c)),
        equation(4, (1, 2, 1), (2, 1, -1), (2, 0, -c)),
        equation(4, (0, 3, 1), (2, 2, -1), (2, 1, -p[7]),
                 (2, 0, -p[6]), (1, 1, -p[5])),
        equation(4, (2, 3, 1), (2, 1, p[4]), (2, 0, p[3]),
                 (1, 1, p[2]), (1, 0, p[1]), (0, 0, p[0])),
    ]
    points, derivs = [], []
    for t in nodes:
        z = sum(p[i]*t**(i-3) for i in range(5, 10))
        assert sum(p[i]*t**i for i in range(5))+t**3*z == 0
        points.append(((1, t, t**3), (1, t, t**3+c*t**2, z)))
        derivs.append(prod(t-u for u in nodes if u != t))
    points.append(((0, 1, 0), (0, 0, 0, 1)))
    scale = lcm(*derivs)
    weights = [scale//a for a in derivs]+[-scale]
    if nodes == list(range(1, 10)):
        assert weights == [(-1)**i*comb(8, i) for i in range(9)]+[-factorial(8)]
    return points, eqs, weights


def test_projective(points, eqs):
    width = len(points[0][1])
    I, J = units(3), units(width)
    assert len(eqs) == rank(eqs) == width+1
    matrices = [outer(x, y) for x, y in points]
    assert rank(matrices) == 3*width-len(eqs)
    assert all(rank(pair) == 2 for pair in combinations(matrices, 2))
    for (x, y), mat in zip(points, matrices):
        assert all(dot(eq, mat) == 0 for eq in eqs)
        directions = [outer(e, y) for e in I]+[outer(x, e) for e in J]
        jacobian = [tuple(dot(eq, v) for v in directions) for eq in eqs]
        assert rank(jacobian) == len(eqs)
    # A rank-one equation would split the points into a set with all left
    # coordinates in a hyperplane and a complement with the right property.
    for mask in range(1 << len(points)):
        left = [x for i, (x, _) in enumerate(points) if mask >> i & 1]
        right = [y for i, (_, y) in enumerate(points) if not (mask >> i & 1)]
        assert rank(left) == 3 or rank(right) == width
    return matrices


def check_cubics(matrices, width):
    """Restrict all 2x2 minors to the linear section, then multiply by variables."""
    basis = []
    for v in matrices:
        if rank(basis+[v]) > len(basis):
            basis.append(v)
    k = len(basis)
    pairs = list(combinations_with_replacement(range(k), 2))
    triples = list(combinations_with_replacement(range(k), 3))
    index = {u: i for i, u in enumerate(triples)}
    minors, cubics = [], []
    for i, j in combinations(range(3), 2):
        for a, b in combinations(range(width), 2):
            def term(x, y):
                return (x[i*width+a]*y[j*width+b]
                        - x[i*width+b]*y[j*width+a])
            poly = [term(basis[h], basis[l]) + (term(basis[l], basis[h]) if h != l else 0)
                    for h, l in pairs]
            minors.append(poly)
            for v in range(k):
                lift = [0]*len(triples)
                for pair, value in zip(pairs, poly):
                    lift[index[tuple(sorted((*pair, v)))]] += value
                cubics.append(lift)
    h2, h3 = len(pairs)-rank(minors), len(triples)-rank(cubics)
    assert h2 == h3 == len(matrices)
    assert rank([tuple(x*y for x, y in combinations_with_replacement(row, 2))
                 for row in matrices]) == len(matrices)
    print(f"  Restricted 2x2 minors: rank {len(pairs)-h2}/{len(pairs)}; "
          f"linear multiples: {len(triples)-h3}/{len(triples)}; H(2)=H(3)={h3}.")


def monomials(x, p):
    return [prod(v) for v in combinations_with_replacement(x, p)]


def minimum_support(rows, dimension):
    # A nonzero evaluation vanishing on a subset exists exactly when
    # restricting to that subset decreases the rank of the evaluation map.
    for size in range(len(rows)-1, dimension-2, -1):
        if any(rank(subset) < dimension for subset in combinations(rows, size)):
            return len(rows)-size
    raise AssertionError("No support found")


def check(name, points, eqs, weights, distances):
    m = len(points[0][1])-1
    n = len(points)
    assert n == comb(m+2, 2) == len(weights) and all(weights)
    print(name)
    matrices = test_projective(points, eqs)
    print(f"  {n} simple points; {1 << n} rank-one equation partitions excluded.")
    check_cubics(matrices, m+1)
    dims, supports = {}, {}
    for p, q in product(range(m+1), range(3)):
        values = [outer(monomials(x, p), monomials(y, q)) for x, y in points]
        dims[p, q] = dimension = rank(values)
        assert dimension == expected_rank(2, m, p, q)
        supports[p, q] = minimum_support(values, dimension)
        assert supports[p, q] == distances[p][q]
        if (p, q) == (m-1, 1):
            assert dimension == n-1
            columns = list(zip(*values))
            assert all(dot(weights, col) == 0 for col in columns)
            assert all(rank(subset) == n-1 for subset in combinations(values, n-1))
            print(f"  Critical ({p},{q}): {len(columns)} moments vanish; weights {weights}.")
    for p, q in product(range(m), range(2)):
        assert dims[p, q]+dims[m-1-p, 1-q] == n
    print("  Evaluation rank / minimum support (rows p, columns q=0,1,2):")
    for p in range(m+1):
        print("   ", "  ".join(f"{dims[p,q]}/{supports[p,q]}" for q in range(3)))


def main():
    if not __debug__:
        raise RuntimeError("Run without -O.")
    check("P2 x P2", *six(), [(6, 4, 1), (4, 2, 1), (1, 1, 1)])
    for nodes in (list(range(1, 10)), [-3]+list(range(1, 9))):
        dep = any(sum(triple) == 0 for triple in combinations(nodes, 3))
        check(f"P2 x P3, nodes={nodes}", *ten(nodes),
              [(10, 7, 1), (8-dep, 4-dep, 1), (5, 2, 1), (1, 1, 1)])


if __name__ == "__main__":
    main()
