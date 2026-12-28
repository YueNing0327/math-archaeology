"""Four unshifted gaps of slopes (1,1,1,s), s=2,3, exact checks. Standard library."""
from fractions import Fraction as Q
from math import comb, prod

from verify_ring_bridge_poles import (comm, elementary, polynomial, response,
                                      scale, sub, zeros)
from verify_ring_edge_depth_finite import delta, require


def plus(left, right):
    return sub(left, scale(right, -1))


def twice(e, x):
    return comm(e, comm(e, x))


def pair(e, x, y):
    d, f = comm(e, x), comm(e, y)
    return sub(comm(comm(d, f), x), comm(e, comm(d, comm(x, y))))


def cyclic(e, x, y, z):
    def term(a, b, c):
        return comm(comm(e, a), comm(b, c))
    return plus(term(x, y, z), plus(term(y, z, x), term(z, x, y)))


def initial(e, f, g, h):
    a, b = comm(e, f), comm(e, g)
    c = sub(comm(e, h), scale(comm(f, g), 3))
    k = twice(e, c)
    pairs = {
        33: (cyclic(e, a, b, comm(f, g)), cyclic(e, a, b, comm(e, h))),
        34: (pair(e, b, a), pair(e, a, comm(f, g))),
        35: (comm(pair(e, a, b), e), cyclic(f, a, b, comm(f, g))),
        40: (twice(e, pair(e, a, c)), pair(e, a, k)),
        44: (twice(e, pair(e, c, a)), pair(e, c, twice(e, a))),
        54: (twice(e, pair(e, c, k)), pair(e, c, twice(e, k))),
    }
    return (a, b, c), pair(e, a, b), pair(e, c, k), pairs


def at_poles(roots, top_zeros, weight):
    # Evaluate the symmetric kernel at distinct poles. Unlike response(),
    # this uses neither the Laurent recurrence nor polynomial remainder.
    m = len(roots)
    den = [prod(r-s for s in roots if s != r) for r in roots]
    c = [Q(prod(r-s for s in top_zeros), q) for r, q in zip(roots, den)]
    moments = [sum(t*r**j for t, r in zip(c, roots)) for j in range(weight)]
    kernel = [(u[0], u[-1], coefficient*prod(moments[i] for i in u[1:-1]))
              for u, coefficient in elementary(weight)]

    def evaluate(x, y):
        return sum(t*x**i*y**j for i, j, t in kernel)

    grid = [[evaluate(x, y) for y in roots] for x in (0,)+roots]
    require(all(grid[i+1][j] == grid[j+1][i]
                for i in range(m) for j in range(i)), "symmetry")

    def apply(vector):
        return [sum(a*b for a, b in zip(row, vector)) for row in grid]

    diag = apply(c)
    lagrange = [polynomial([-s for s in roots if s != r]) for r in roots]
    M = [[Q(0)]*m for _ in roots]
    for j in range(1, m):
        t = [Q(r**(m-1-j), q) for r, q in zip(roots, den)]
        p = apply(t)
        v = [c[i]*p[i+1]+(diag[0]-diag[i+1])*t[i] for i in range(m)]
        require(sum(t) == sum(v) == 0, "zero-sum space")
        M[0][j] = p[0]
        for i in range(1, m):
            M[i][j] = sum(a*row[i] for a, row in zip(v, lagrange))
    return tuple(map(tuple, M))


def check_matrices(s):
    weights = (3, 5, 7, 9)
    for roots, top in (((1, -3), (2, -5)), ((1, 4, 7), (2, -3, -8)),
                       ((-1, 0, 3), (2, -1, 4))):
        mats = [at_poles(roots, top, w) for w in weights]
        require(mats == [response(polynomial([-i for i in top]),
                                  polynomial([-i for i in roots]), w)
                         for w in weights], ("pole coordinates", roots))
        _, u, v, pairs = initial(*mats)
        require(u == v == zeros(len(roots)) and
                all(t == u for pair_ in pairs.values() for t in pair_),
                ("two or three lines", roots))
    mats = [response([1], polynomial((-1, -1, -1, -s)), w) for w in weights]
    for w, matrix in zip(weights, mats):
        interpolated = zeros(4)
        for j in range(1, 13):
            value = at_poles((1, 1-j, 1-2*j, s), (0,)*4, w)
            interpolated = plus(interpolated, scale(value, (-1)**(j-1)*comb(12, j)))
        require(interpolated == matrix, ("repeated poles by interpolation", w))
    require(s != 2 or mats[0] == ((0, 10, 1, 0), (0, 31, -2, -5), (0, -31, 7, 7),
                        (0, 10, -2, 0)), "weight three")
    print("PASS: symmetric kernel at simple poles; all four matrices at the triple pole.")
    return mats


def mod(value, p):
    return value.numerator*pow(value.denominator, -1, p) % p


def modular(matrix):
    return tuple(tuple(mod(t, 101) for t in row) for row in matrix)


def pure(matrix):
    return all(not v for row in matrix[1:] for v in row)


def check_period(pair_a, pair_b, e_a, e_b, expected):
    matrices = tuple(map(modular, pair_a+pair_b))
    e = tuple(map(modular, (e_a, e_b)))
    product = 1
    for j in range(102):
        if j == 1:
            start = matrices
        if j == 101:
            require(matrices == start, "four full commutator matrices agree")
            break
        a, b, c, d = (x[0][-1] for x in matrices)
        determinant = (a*d-b*c) % 101
        require(determinant, ("singular", j))
        if j == 0:
            first = determinant
        else:
            product = product*determinant % 101
        matrices = tuple(modular(comm(x, e[i//2])) for i, x in enumerate(matrices))
    require((first, product) == expected, ("period", first, product))


def check_depth(e, basic, special, s):
    require(pure(special) and special[0][-1] and comm(special, e)[0][-1],
            ("pure row at 48 and 51", s))
    targets = {2: (3, 55, 60), 3: (19, 43, 53)}
    for matrix, w, count, target in zip(basic, (8, 10, 12), (15, 14, 14), targets[s]):
        result = 1
        for _ in range(count):
            result = result*mod(matrix[0][-1], 67) % 67
            matrix = comm(matrix, e)
        require(result == target, ("short chains", s, w))
    print("PASS: short depth tests at slopes (1,1,1,%d)." % s)


def main():
    delta()  # Checks all 4096 binary words for the depth-four cancellation.
    e, f = check_matrices(2), check_matrices(3)
    basis, a, b, pairs = initial(*e)
    other, c, d, more = initial(*f)
    require((a[0][-1], c[0][-1]) == (-90001294700, -15474712503780), 32)
    require(tuple(x[0][-1] for x in pairs[33]+more[33]) ==
            (2225157732725, -Q(7477409841625, 18),
             Q(4586934435014403, 4), -205008367021722), 33)
    print("PASS: weight 32 and the two independent columns at weight 33.")
    expected = {33: (21, 80), 34: (99, 13), 35: (58, 69),
                40: (43, 22), 44: (80, 56), 54: (66, 78)}
    for w, target in expected.items():
        if w >= 40:
            require(all(map(pure, pairs[w]+more[w])), ("pure row", w))
        check_period(pairs[w], more[w], e[0], f[0], target)
        print("PASS: start", w, "first determinant and period product:", target)
    check_depth(e[0], basis, b, 2)
    check_depth(f[0], other, d, 3)


if __name__ == "__main__":
    main()
