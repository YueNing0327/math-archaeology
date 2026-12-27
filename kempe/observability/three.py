"""Exact finite audits for three.md. No claim to construct the generic curves."""
from fractions import Fraction as F
from itertools import product

if __package__:
    from .pair_second import rank
else:
    from pair_second import rank


def check_jets(g):
    """Sample smooth germ y=(1+x)^(1/d), degree-(g-1) jet map in section 2."""
    d = 4*g
    length = g*(g+1)//2
    columns = []
    for b in range(g):
        for a in range(g-b):
            col = [F(0)]*a+[F(1)]
            while len(col) < length:
                k = len(col)-a
                col.append(col[-1]*(F(b, d)-k+1)/k)
            columns.append(col)
    assert rank(columns) == length


def check_nodes(r):
    """Two products of r distinct conics, testing the mixed node map in 3.2.

    These products are used only for the node calculation. In each pair the
    four values are represented in the basis 1, x, y, xy of the node ring.
    """
    for i, j in product(range(1, r+1), range(r+1, 2*r+1)):
        xx = -F(1, i*i+j*j)
        yy = F(i*i*j*j, i*i+j*j)
        assert yy == i**4*xx+i*i == j**4*xx+j*j
        for k in range(1, 2*r+1):
            if k not in (i, j):
                assert yy != k**4*xx+k*k
        # Products of entries of (i²x, i-y), (j²x, j-y).
        cols = [[i*i*j*j*xx, 0, 0, 0],
                [0, i*i*j, 0, -i*i],
                [0, i*j*j, 0, -j*j],
                [i*j+yy, 0, -i-j, 0]]
        assert rank(cols) == 4
    return 4*r*r


def zeros(n):
    return [[F(0) for _ in range(n)] for _ in range(n)]


def add_term(matrix, scalar, direction, scale=F(1)):
    """Add scale * Schur(scalar) * vv^t to the final len(v) coordinates."""
    assert scale > 0
    m, n = len(scalar)-1, len(matrix)
    pos = m+n-len(direction)
    out = zeros(m+n)
    for i, row in enumerate(matrix):
        out[m+i][m:] = row
    for i in range(m):
        for j in range(m):
            out[i][j] = scale*scalar[i][j]
        for j, v in enumerate(direction):
            out[i][pos+j] = out[pos+j][i] = scale*scalar[i][-1]*v
    for i, v in enumerate(direction):
        for j, w in enumerate(direction):
            out[pos+i][pos+j] += scale*scalar[-1][-1]*v*w
    return out


def schur(matrix):
    """Eliminate all but the last coordinate; check every pivot is positive."""
    a = [list(map(F, row)) for row in matrix]
    for k in range(len(a)-1):
        assert a[k][k] > 0
        for i in range(k+1, len(a)):
            if not a[i][k]:
                continue
            factor = a[i][k]/a[k][k]
            for j in range(k+1, len(a)):
                a[i][j] -= factor*a[k][j]
    return a[-1][-1]


def model(d, u, y):
    """A slice transverse to a sample boundary point: alpha=16/25, beta=9/25."""
    a, b = F(4, 5), F(3, 5)
    c = a*a-b*b
    # At y=0 the two inverse corner entries are prescribed, as in (3).
    parts = []
    for sign, weight in [(1, a*a), (-1, b*b)]:
        tau = 1+sign*u/(2*weight)
        mat = zeros(d+1)
        mat[0][0] = 1/tau+y
        for k in range(1, d):
            val = F(sign, k+2)
            mat[k][0] = mat[0][k] = val
            mat[0][0] += val*val
            mat[k][k] = 1+y
        mat[0][d] = mat[d][0] = mat[d][d] = F(1)
        parts.append(mat)
    minus, plus = parts
    # Compress the block diagonal R to q-perp, q=(a e1,-b e1).
    # A unit vector in the corner-coordinate plane is (b e1,a e1).
    compressed = zeros(2*d)
    compressed[-1][-1] = F(1)
    compressed[0][-1] = compressed[-1][0] = 2*a*b
    for mat, weight, offset in [(minus, b, 0), (plus, a, d-1)]:
        compressed[0][0] += weight*weight*mat[0][0]
        for i in range(1, d):
            compressed[0][i+offset] = compressed[i+offset][0] = weight*mat[0][i]
            compressed[i+offset][i+offset] = mat[i][i]
    compressed[-1][-1] -= c*c
    square = add_term(compressed, minus, [1], 4*c*a*a)
    assert len(square) == 3*d
    if not y:
        assert 2*a*a*schur(minus) == -u
        assert 2*b*b*schur(plus) == u
        assert schur(square) == u*u

    def terminal(name):
        mat = zeros(2)
        mat[0][0] = 1
        if name != "-b":
            mat[-1][-1] = 1
            mat[0][1] = mat[1][0] = 1
        mat = add_term(mat, square, [1, 0])
        if name != "+b":
            sign = -1 if name == "+a" else 1
            mat = add_term(mat, plus, [1, sign], b*b)
            mat = add_term(mat, minus, [1, -sign], a*a)
        if name in ("+a", "-a"):
            mat = [[F(x)/2 for x in row] for row in mat]
        assert len(mat) == (3 if name == "+b" else 5)*d+1
        return mat

    return [terminal(name) for name in ("+a", "-a", "+b", "-b")]


def chain(z, s):
    mat = zeros(s+1)
    for i in range(s):
        mat[i][i] = 1
        mat[i][i+1] = mat[i+1][i] = z
    return mat


def check_circle(d, u):
    a, b = u/(1+u*u), u*u/(1+u*u)
    on = model(d, u, F(0))
    assert list(map(schur, on)) == [a, -a, b, -b]
    below = model(d, u, -F(1, 100000))
    above = model(d, u, F(1, 100000))
    for i in range(4):
        lo, mid, hi = map(schur, (below[i], on[i], above[i]))
        assert lo <= mid <= hi
        if i == 2:
            assert lo < mid < hi
    if u <= 0:
        return
    for s in (1, 3, 7):
        gap = b*u**(2*s)*(1-u*u)/(1-u**(2*s+2))
        assert b+schur(chain(a, s)) == gap > 0
        y = -gap/1000
        z = a+gap
        _, left, right, _ = model(d, u, y)
        left[-1][-1] += z
        right = add_term(right, chain(z, s), [1])
        assert schur(left) > 0 and schur(right) > 0
        assert len(left)+len(right)+2*d == 10*d+s+2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for g in range(2, 7):
        check_jets(g)
        count = check_nodes(2*g)
        print(f"d={4*g}: jet rank {g*(g+1)//2}, mixed node rank {count}")
    for d, u in product((2, 4, 8), (F(-1, 16), F(0), F(1, 8), F(1, 32))):
        check_circle(d, u)
    print("Passed: four signed Schur outputs, monotonicity and finite-chain gaps.")
