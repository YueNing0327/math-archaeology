"""Exact finite checks for pair-second.md, not a generator of arbitrary pencils.

The homogeneous polynomial calculations set w=1 throughout. A dictionary maps
the powers of x and y to a coefficient. Python 3, standard library only.
"""
from fractions import Fraction as F
from itertools import product
from math import comb

if __package__:
    from .tree import inertia
else:
    from tree import inertia


def rank(rows):
    """Incremental exact row reduction."""
    pivots = {}
    for row in rows:
        values = list(map(F, row))
        for i, x in enumerate(values):
            if not x:
                continue
            if i not in pivots:
                pivots[i] = [v/x for v in values]
                break
            values[:] = [v-x*w for v, w in zip(values, pivots[i])]
    return len(pivots)


def multiply(*polys):
    out = {(0, 0): 1}
    for poly in polys:
        old, out = out, {}
        for (a, b), c in old.items():
            for (i, j), k in poly.items():
                key = (a+i, b+j)
                out[key] = out.get(key, 0) + c*k
    return out


def powers(degree):
    return [(a, b) for b in range(degree+1) for a in range(degree-b+1)]


def adj(i):
    """Adjugate of the unsigned i-th block."""
    x = {(1, 0): -i*i}
    return [[{(0, 1): 1, (0, 0): i}, x], [x, {(0, 1): 1, (0, 0): -i}]]


def check_block_ranks(r):
    """Two explicit choices of C whose quadratic images agree modulo H.

    For the flipped pairs use C = sqrt(kappa) * [[0,1/i²],[-1/j²,0]].
    Only its square enters the image. The nonzero sqrt(kappa) in a whole
    group of differential columns may be dropped in a rank computation.
    """
    indices = range(1, r+1)
    basis = powers(2*r)
    forms = {i: {(0, 2): 1, (2, 0): -i**4, (0, 0): -i*i} for i in indices}

    def column(poly):
        return [poly.get(key, 0) for key in basis]

    def outside(*omit):
        return multiply(*(forms[k] for k in indices if k not in omit))

    block = [column(multiply(outside(i), {key: 1})) for i in indices for key in powers(2)]
    assert rank(block) == 5*r+1
    images = []
    for flip in (False, True):
        jacobian = list(block)
        image = [F(0)]*len(basis)
        for i, j in ((i, j) for i in indices for j in indices if i < j):
            c = [[1, 0], [0, 0]]
            factor = -1
            if flip and j == r:
                c = [[0, F(1, i*i)], [-F(1, j*j), 0]]
                factor = F(i**4*j**4, (i*i+j*j)*(j-i)**2)
            left, right, rest = adj(i), adj(j), outside(i, j)
            for u, v in product(range(2), repeat=2):
                # Entry of F_hat_ij * adj(L_i) C adj(L_j), a derivative
                # column up to a nonzero scalar.
                entry = [F(0)]*len(basis)
                for p, q in product(range(2), repeat=2):
                    if c[p][q]:
                        col = column(multiply(rest, left[u][p], right[q][v]))
                        entry = [x+c[p][q]*y for x, y in zip(entry, col)]
                jacobian.append(entry)
                image = [x+factor*c[u][v]*y for x, y in zip(image, entry)]
        assert rank(jacobian) == len(basis)
        images.append(image)
    delta = [x-y for x, y in zip(*images)]
    assert rank(block+[delta]) == 5*r+1
    return 5*r+1, len(basis)


def determinant(rows):
    matrix = [list(map(F, row)) for row in rows]
    det = 1
    for i in range(len(matrix)):
        if not matrix[i][i]:
            k = next((k for k in range(i+1, len(matrix)) if matrix[k][i]), None)
            if k is None:
                return F(0)
            matrix[i], matrix[k] = matrix[k], matrix[i]
            det = -det
        pivot = matrix[i][i]
        det *= pivot
        for k in range(i+1, len(matrix)):
            scale = matrix[k][i]/pivot
            matrix[k] = [x-scale*y for x, y in zip(matrix[k], matrix[i])]
    return det


def check_second_term(r, sign):
    """Interpolate det of the full matrix; independently evaluate (1)."""
    n = 2*r
    base, cross, diag = ([[0]*n for _ in range(n)] for _ in range(3))
    x, y, w = 1, 2, 3
    for i in range(1, r+1):
        s = sign if i == r else 1
        k = 2*i-2
        base[k][k], base[k+1][k+1] = s*(y-i*w), s*(y+i*w)
        base[k][k+1] = base[k+1][k] = s*i*i*x
        diag[k][k], diag[k+1][k+1] = i*w, y-i*x
        diag[k][k+1] = diag[k+1][k] = x
        for a in (k, k+1):
            for b in range(k):
                cross[a][b] = cross[b][a] = w*(1+(2*a+3*b) % 7)

    def value(t):
        return determinant([[base[i][j]+t*cross[i][j]+t*t*diag[i][j]
                             for j in range(n)] for i in range(n)])

    # det is of degree at most 2n in epsilon; Lagrange interpolation at 0..2n.
    grid = range(2*n+1)
    coeff = [F(0)]*3
    for t in grid:
        row = [value(t), F(0), F(0)]
        for j in grid:
            if j != t:
                row = [(u-j*v)/(t-j) for u, v in zip([0]+row, row)]
        coeff = [x+y for x, y in zip(coeff, row)]
    assert coeff[1] == 0

    def adj_entry(a, b):
        return base[a ^ 1][a ^ 1] if a == b else -base[a][b]

    def outside(*omit):
        out = 1
        for k in range(0, n, 2):
            if k not in omit:
                out *= base[k][k]*base[k+1][k+1]-base[k][k+1]**2
        return out

    assert coeff[0] == outside()
    expected = 0
    for k in range(0, n, 2):
        for a, b in product((k, k+1), repeat=2):
            expected += outside(k)*adj_entry(a, b)*diag[b][a]
            for j in range(k+2, n, 2):
                for p, q in product((j, j+1), repeat=2):
                    expected -= (outside(k, j)*adj_entry(a, b)*cross[b][p]
                                 *adj_entry(p, q)*cross[a][q])
    assert expected == coeff[2]


def check_jet(d):
    """Original monomial basis, before conversion to Vandermonde form."""
    size = comb(d+2, 2)-1
    cols = []
    for a, b in powers(d):
        if b == d:
            continue
        row = [F(0)]*a+[F(1)]
        while len(row) < size:
            k = len(row)-a
            row.append(row[-1]*(F(b, d)-k+1)/k)
        cols.append(row)
    assert rank(cols) == len(cols) == size
    return size


def check_example():
    for x in (F(-1, 4), F(0), F(1, 4)):
        y = x*x/2
        matrix = [[y, x, 0, 0], [x, 2+y, 0, 0],
                  [0, 0, -y, x], [0, 0, x, y-2]]
        assert inertia(matrix) == ((1, 0, 3) if x else (1, 2, 1))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    check_example()
    print("Four-by-four example: inertia (1,2,1) at zero, (1,0,3) at x=+/-1/4.")
    for r in range(1, 5):
        block, full = check_block_ranks(r)
        for sign in (-1, 1):
            check_second_term(r, sign)
        jet = check_jet(2*r)
        print(f"r={r}: block rank={block}, full rank={full}, jet rank={jet}; "
              "both signs and quadratic terms checked.")
