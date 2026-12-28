"""Exact chained-centre certificates for simplex.md (standard Python 3.11+).

All root, rank, derivative and existence tests are rational. Decimal arithmetic
only supplies trial lower-triangular loadings, never the final inequalities.
"""
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import combinations

if __package__:
    from . import cluster
else:
    import cluster


def transpose(X):
    return list(zip(*X))


def matmul(X, Y):
    return [[cluster.dot(r, c) for c in transpose(Y)] for r in X]


def gram(X):
    return matmul(X, transpose(X))


def one(x):
    return sum(map(abs, x))


def inf_norm(X):
    return max(map(one, X))


def cholesky(X):
    out = [[Decimal(0)]*len(X) for _ in X]
    for i in range(len(X)):
        for j in range(i+1):
            x = X[i][j]
            v = Decimal(x.numerator)/Decimal(x.denominator)-cluster.dot(out[i], out[j])
            out[i][j] = v.sqrt() if i == j else v/out[j][j]
    return [[Q(v) for v in row] for row in out]


def inverse(X):
    n = len(X)
    M = [list(row)+[Q(int(i == j)) for j in range(n)] for i, row in enumerate(X)]
    for i in range(n):
        p = next(j for j in range(i, n) if M[j][i])
        M[p], M[i] = M[i], M[p]
        c = M[i][i]
        M[i] = [x/c for x in M[i]]
        for j in range(n):
            if i != j:
                c = M[j][i]
                M[j] = [y-c*x for x, y in zip(M[i], M[j])]
    return [r[n:] for r in M]


def simplex_target(m):
    # Distances from 0 and between any two distinct vectors are 1.
    return [[Q(1+int(i == j), 2) for j in range(m)] for i in range(m)]


def seed(G, B):
    """Rounded parameters, not presumed to solve the regularity equations."""
    with localcontext() as ctx:
        ctx.prec = 120
        U, V = cholesky(G), cholesky(B)
        return [[Q(round(x*10**42), 10**42) for x in row] for row in matmul(U, inverse(V))]


def coloring(m):
    # Color 0 is red. Column index j is zero-based and its centre is (j+1)*tau.
    extra = 0
    colors = []
    for count in range(m+1, 1, -1):
        first = extra if count % 2 else 0
        colors.append([(first+k) % 2 for k in range(count)])
        extra ^= count % 2
    outside = [(-1, 1)] if extra else [(-1, 0), (-2, 1)]
    return colors, outside


def factors(tau, colors, outside, shifts=None, w=0, row=0):
    roots = [[x for x, c in outside if c == i] for i in (0, 1)]
    for j, choices in enumerate(colors):
        for k, color in enumerate(choices):
            # Row numbers start at 1; 0 is the base configuration.
            flip = (j < row and k in (row-j-1, row-j))
            x = (j+1)*tau+(w*shifts[j][k] if w else 0)
            roots[color ^ int(flip)].append(x)
    assert len(roots[0]) == len(roots[1])
    if w:
        assert len(set(roots[0]+roots[1])) == 2*len(roots[0])
    return tuple(cluster.polynomial(r) for r in roots)


def tangent_columns(tau, colors, outside):
    A, B = factors(tau, colors, outside)
    cols = []
    n = len(A)
    for j in range(len(colors)):
        divisor = [-(j+1)*tau, 1]
        x, y = cluster.division(A, divisor), cluster.division(B, divisor)
        col = cluster.combine((1, cluster.sym(A, y, n)), (-1, cluster.sym(x, B, n)))
        assert not any(cluster.read(col))
        cols.append(col)
    return cols


def displacements(colors, C):
    shifts = []
    for j, choices in enumerate(colors):
        col = [Q(0)]
        for k, color in enumerate(choices[:-1]):
            col.append(col[-1]+(-1)**color*C[j+k][j])
        shifts.append(col)
    return shifts


def jacobian(G):
    # In coordinates C'=(I+Y)C, Y lower triangular, dG=YG+G Y^T.
    pairs = [(i,j) for i in range(len(G)) for j in range(i+1)]
    return [[int(i == a)*G[b][j]+int(j == a)*G[i][b] for a,b in pairs]
            for i,j in pairs]


def check_linearization(tau, colors, outside, shifts, linear):
    """Differentiate the two factor products directly, before any Gram operation."""
    derivatives = []
    for row in range(len(colors)+1):
        x, y = factors(tau, colors, outside)
        dx, dy = [0]*len(x), [0]*len(y)
        for j, choices in enumerate(colors):
            divisor = [-(j+1)*tau, 1]
            for k, color in enumerate(choices):
                flip = (j < row and k in (row-j-1, row-j))
                v = -shifts[j][k]
                if color ^ int(flip):
                    dy = cluster.combine((1, dy), (v, cluster.division(y, divisor)))
                else:
                    dx = cluster.combine((1, dx), (v, cluster.division(x, divisor)))
        derivatives.append(cluster.combine((1, cluster.sym(dx, y, len(x))),
                                           (1, cluster.sym(x, dy, len(x)))))
    for i, vector in enumerate(linear):
        assert vector == cluster.combine((1, derivatives[i+1]), (-1, derivatives[0]))


def true_matrices(tau, w, C, colors, outside, linear, tail):
    """Exact rational instance at the centre of the parameter box."""
    m = len(C)
    shifts = displacements(colors, C)
    points = []
    for row in range(m+1):
        red, blue = factors(tau, colors, outside, shifts, w, row)
        value = cluster.times(red, blue)
        if not row:
            target = value
        assert value == target
        H = cluster.sym(red, blue, len(red))
        assert cluster.read(H) == target
        points.append(H)
    differences = [cluster.combine((1/w, p), (-1/w, points[0])) for p in points[1:]]
    for u, v in zip(differences, linear):
        assert one(cluster.combine((1, u), (-1, v))) <= tail
    G = gram(differences)
    # All m+1 vertices form a genuine simplex already, before correction.
    assert max_gap(G, simplex_target(m)) < Q(1, 10**32)
    return max(abs(cluster.dot(c, c)-1) for a, b in combinations(points, 2)
               for c in [cluster.combine((1/w, a), (-1/w, b))])


def max_gap(A, B):
    return max(abs(x-y) for row, col in zip(A, B) for x, y in zip(row, col))


def certificate(m):
    tau, w, radius = Q(1, 10), Q(1, 10**42), Q(1, 10**10)
    colors, outside = coloring(m)
    red, blue = factors(tau, colors, outside)
    d = len(red)-1
    assert m*tau <= 2
    count = m*(m+1)//2+m
    assert 2*d == count+2-count%2
    cols = tangent_columns(tau, colors, outside)
    target = simplex_target(m)
    C = seed(target, gram(cols))
    assert all(C[i][i] > 0 and not any(C[i][i+1:]) for i in range(m))
    linear = matmul(C, cols)
    G0 = gram(linear)
    err = max_gap(G0, target)
    assert err < Q(1, 10**38)
    derivative = jacobian(G0)
    inv = inverse(derivative)
    assert inf_norm(inv) < 6
    assert all(row[i] == 1 and one(row) == 1
               for i, row in enumerate(matmul(derivative, inv)))
    # Radius is the maximum absolute entry of lower-triangular Y in C'=(I+Y)C.
    shifts = displacements(colors, C)
    check_linearization(tau, colors, outside, shifts, linear)
    gap = min(abs(x-y) for group in shifts for x, y in combinations(group, 2))
    assert gap > Q(1, 50) and inf_norm(C) < 3000
    movement = m*m*radius*inf_norm(C)
    assert movement < Q(1, 100000) and 2*movement < gap
    X = 20_000
    assert m*inf_norm(C)+movement <= X
    assert 2*w*X < tau
    # Each unperturbed factor has coefficient norm <=3, its slope norm <=X.
    # The binomial majorant of terms of degree >=2 for wX<=1 is (wX)^2*4^(2d).
    # Subtract the base point and divide by w to obtain the next bound.
    tail = 2*w*4**(2*d)*X**2
    assert tail < Q(1, 10**15)
    quadratic = 2*(m*radius)**2
    assert (1+m*radius)**2 * 2 < 4
    # Each row of (I+Y) times the linear displacement has Euclidean norm < 2;
    # hence each Gram entry is perturbed by at most 4*tail+tail^2.
    assert inf_norm(inv)*(err+quadratic+4*tail+tail**2) < radius
    centre = true_matrices(tau, w, C, colors, outside, linear, tail)
    assert centre < Q(1, 10**33)
    print(f"n={m+1}, degree={2*d}, Jacobian={len(derivative)}, "
          f"min gap={float(gap):.6g}, trial squared-distance error={float(centre):.3g}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    for dimension in range(2, 7):
        certificate(dimension)
