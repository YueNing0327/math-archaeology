"""Exact checks for the product construction in product.md (Python 3.11+).

    python -B kempe/observability/product.py
    python -B kempe/observability/product.py 2

Default: a=1,2,3. Full rational inertia at sample points for a=1,2;
for all three sizes: exact series through degree D and a rigorous all-small-t
eigenvalue estimate. This is not the proof excluding every lower-degree arc.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import product

if __package__:
    from .tree import inertia
else:
    from tree import inertia


def zeros(n, m):
    return [[0]*m for _ in range(n)]


def transpose(matrix):
    return list(map(list, zip(*matrix)))


def trace(matrix):
    return sum(row[i] for i, row in enumerate(matrix))


def coefficient(u, v, d):
    # The two inputs have zero constant coefficients.
    return sum(u[i]*v[d-i] for i in range(1, d))


def dot_series(row, col, degree):
    out = [0]*(degree+1)
    for left, right in zip(row, col, strict=True):
        if not any(left) or not any(right):
            continue
        terms = [(i, x) for i, x in enumerate(left) if x]
        other = [(i, x) for i, x in enumerate(right) if x]
        for i, x in terms:
            for j, y in other:
                if i+j > degree:
                    break
                out[i+j] += x*y
    return out


def symmetric_product(rows, degree):
    n = len(rows)
    out = zeros(n, n)
    for i in range(n):
        for j in range(i+1):
            out[i][j] = out[j][i] = dot_series(rows[i], rows[j], degree)
    return out


def parameter_map(function, point):
    x, w, w1, w2, p = point
    return (function(x), function(w),
            *([[function(value) for value in row] for row in matrix]
              for matrix in (w1, w2, p)))


def evaluate(curve, t, truncate=False):
    def horner(poly):
        value = F(0)
        for c in reversed(poly[:-1] if truncate else poly):
            value = t*value+c
        return value
    return parameter_map(horner, curve)


class Grid:
    def __init__(self, a):
        if type(a) is not int or a <= 0:
            raise ValueError("a must be a positive integer")
        self.a, self.h, self.c = a, 2*a, 2*a-1
        self.m = a*a
        self.degree = 2**(self.m+1)
        self.size = self.h+self.c
        self.sigma = F(1, self.size+2)
        self.n = 2*self.size+5
        self.cells = list(product(range(a), repeat=2))
        self.colors = [i-j+a-1 for i, j in self.cells]
        self.slots = [((i, color), (a+j, color))
                      for (i, j), color in zip(self.cells, self.colors)]
        assert len({slot for pair in self.slots for slot in pair}) == 2*self.m

    def wiring(self):
        # Independently check the prescribed order via the actual table slots.
        q = [[None]*self.c for _ in range(self.h)]
        for ell, pair in enumerate(self.slots):
            for i, j in pair:
                q[i][j] = ell
        for ell, (i, j) in enumerate(self.cells):
            terms = [(p, r) for p, r in zip(q[i], q[self.a+j])
                     if p is not None and r is not None]
            assert terms.count((ell, ell)) == 1
            assert all(max(p, r) > ell or p == r == ell for p, r in terms)

    def pencil(self, point):
        """Assemble the original 8a+3 symmetric matrix, without any elimination."""
        t, w, w1, w2, p = point
        a, h, c, size = self.a, self.h, self.c, self.size
        assert len(w1) == len(p) == h and len(w2) == c
        assert w1 == transpose(w1) and w2 == transpose(w2)
        assert all(len(row) == c for row in p)
        matrix = zeros(self.n, self.n)
        xx = [t]+[w1[i][a+j] for i, j in self.cells]
        z = xx[-1]
        # First two diagonal blocks.
        for i in range(c):
            matrix[i][i] = 1
            for j in range(c):
                matrix[size+h+i][size+h+j] = w2[i][j]
        for i in range(h):
            matrix[size+i][size+i] = 1
            for j in range(h):
                matrix[c+i][c+j] = w1[i][j]
            for j in range(c):
                matrix[size+i][size+h+j] = matrix[size+h+j][size+i] = p[i][j]
        contractions = []
        for ell, (i, j) in enumerate(self.cells):
            color = i-j+a-1
            matrix[color][c+i] = matrix[c+i][color] = xx[ell]
            matrix[color][c+a+j] = matrix[c+a+j][color] = xx[ell]
            contractions.append(p[i][color]+p[a+j][color])
        alpha = contractions[0]
        for (i, j), value in zip(self.cells, contractions[1:]+[z], strict=True):
            matrix[size+i][size+a+j] = matrix[size+a+j][size+i] = value
        # Hyperbolic pivot, then the final 2x2 block.
        matrix[-5][-4] = matrix[-4][-5] = 1
        matrix[-5][-3] = matrix[-3][-5] = t
        matrix[-4][-3] = matrix[-3][-4] = -alpha
        matrix[-3][-3] = -trace(w1)-trace(w2)-w
        matrix[-2][-2] = 1
        matrix[-2][-1] = matrix[-1][-2] = z
        matrix[-1][-1] = w
        assert matrix == transpose(matrix)
        return matrix

    def branch(self):
        """Build x_1=t, E=UV^T, P=HQ in Q[t]/(t^(D+1)), before slacks."""
        d, a = self.degree, self.a
        xx = zeros(self.m+1, d+1)
        xx[0][1] = 1
        # Q, X and B retain references to the evolving coefficient lists.
        q = [[[0]*(d+1) for _ in range(self.c)] for _ in range(self.h)]
        for ell, pair in enumerate(self.slots):
            for i, j in pair:
                q[i][j] = xx[ell]
        p = [[[0]*(d+1) for _ in range(self.c)] for _ in range(self.h)]
        off = zeros(self.m, d+1)
        off[-1] = xx[-1]
        # Only occupied Q slots enter products in (H-I)Q.
        terms = []
        for i, j in self.cells:
            terms.extend((p[i][col], off[i*a+j], q[a+j][col])
                         for col in range(self.c) if 0 <= j+col-a+1 < a)
            terms.extend((p[a+j][col], off[i*a+j], q[i][col])
                         for col in range(self.c) if 0 <= i-col+a-1 < a)
        for k in range(1, d+1):
            for ell, (i, j) in enumerate(self.cells):
                xx[ell+1][k] = sum(coefficient(xx[i*a+j+h], xx[(i-h)*a+j], k)
                                   for h in range(max(-j, i+1-a), min(a-j, i+1)))
            for ell, pair in enumerate(self.slots):
                for i, j in pair:
                    p[i][j][k] = xx[ell][k]
            for target, b, value in terms:
                target[k] += coefficient(b, value, k)
            for ell, ((i, c), (j, _)) in enumerate(self.slots[1:]):
                off[ell][k] = p[i][c][k]+p[j][c][k]
        for ell, poly in enumerate(xx):
            assert next((i, x) for i, x in enumerate(poly) if x) == (2**ell, 1)
        return xx, q, p, off

    def curve(self):
        """Check the branch by a second, direct multiplication of formal matrices."""
        d, a, h, c = self.degree, self.a, self.h, self.c
        xx, q, p, off = self.branch()
        z = xx[-1]
        w1 = symmetric_product(q, d)
        for ell, (i, j) in enumerate(self.cells):
            assert w1[i][a+j] == xx[ell+1]          # E=UV^T
        for i in range(h):
            if i < a:
                factors, rows = off[i*a:(i+1)*a], q[a:]
            else:
                factors, rows = off[i-a::a], q[:a]
            for j, col in enumerate(zip(*rows)):
                delta = dot_series(factors, col, d)
                assert all(x == y+z0 for x, y, z0 in zip(p[i][j], q[i][j], delta))
        w2 = [[dot_series(left, right, d) for right in transpose(q)] for left in transpose(p)]
        assert w2 == transpose(w2)                     # P^T Q=Q^T H Q
        for block in (w1, w2):
            for i, row in enumerate(block):
                row[i][d] += self.sigma
        w = [0]*d+[1+self.sigma]
        for k in range(d+1):
            alpha = p[0][a-1][k-1]+p[a][a-1][k-1] if k else 0
            total = sum(row[i][k] for block in (w1, w2) for i, row in enumerate(block))
            target = self.sigma if k == d else 0
            assert 2*alpha-total-w[k] == target
            assert w[k]-coefficient(z, z, k) == target
        return xx[0], w, w1, w2, p


def affine_check(grid):
    """A generic exact interpolation check, not restricted to points on the arc."""
    a, h, c = grid.a, grid.h, grid.c
    zero = (0, 0, zeros(h, h), zeros(c, c), zeros(h, c))
    origin = grid.pencil(zero)
    parameters = grid.size*(grid.size+1)//2+2

    def test_point(vector):
        iterator = iter(vector)
        t, w = next(iterator), next(iterator)
        w1, w2, p = zeros(h, h), zeros(c, c), zeros(h, c)
        for block in (w1, w2):
            for i in range(len(block)):
                for j in range(i, len(block)):
                    block[i][j] = block[j][i] = next(iterator)
        for i, j in product(range(h), range(c)):
            p[i][j] = next(iterator)
        assert next(iterator, None) is None
        return t, w, w1, w2, p

    values = [F((-1)**i*(i+1), i+2) for i in range(parameters)]
    point = test_point(values)
    matrix = grid.pencil(point)
    predicted = [line[:] for line in origin]
    for k, value in enumerate(values):
        direction = grid.pencil(test_point([int(k == j) for j in range(parameters)]))
        for i, row in enumerate(direction):
            for j, v in enumerate(row):
                if v != origin[i][j]:
                    predicted[i][j] += value*(v-origin[i][j])
    assert predicted == matrix
    # At a generic point independently test <P,Q> = t*alpha + <E,B> - z^2.
    t, _, w1, _, p = point
    inner = sum(matrix[j][c+i]*p[i][j] for i, j in product(range(h), range(c)))
    coupling = sum(w1[i][a+j]*matrix[grid.size+i][grid.size+a+j] for i, j in grid.cells)
    assert inner == -t*matrix[-4][-3]+coupling-matrix[-2][-1]**2
    assert inertia(origin) == (1, 4*a+1, 4*a+1)


def small_radius(grid, curve):
    """For every 0<|t|<=2^-power certify |lambda_2/t^D - sigma|<sigma/100.

    Congruence by T=diag([I,-C;0,I]) for C=Q^T,Q,(-alpha,t)^T,z in order.
    Pivot blocks A(t)=I,H,hyperbolic,1. Off-pivots vanish through D; each
    lower residual is sigma*t^D I modulo t^(D+1), by Grid.curve above.
    E.g. P-HQ vanishes and the second residual is W2-P^T Q modulo t^(D+1).
    Every entry of M and T has coefficient l1 norm <= K below. Thus
      ||A(t)-A(0)|| <= n*K*|t|,
      ||T^T M T - diag(A(t), sigma*t^D I)|| <= (n*K)^3 |t|^(D+1),
      ||T^T T - I|| <= (n*K)^2 |t|.
    These are operator norms via entry bounds; regrouping blocks is implicit.
    At shifts sigma*(1 +/- .01)*t^D the combined error is bounded by
    2*(n*K)^3*|t|^(D+1). It cannot change inertia at either shift since
    the pivots stay at distance >1/2 from zero and the lower block gap
    is sigma*|t|^D/100. The radius is conservative, not a numerical fit.
    """
    t, w, *blocks = curve
    polys = [t, w]+[poly for matrix in blocks for row in matrix for poly in row]
    assert all(not poly[0] for poly in polys)
    bound = 1+sum(abs(v) for poly in polys for v in poly)
    r = grid.n*bound
    target = 200*r**3/grid.sigma
    power = (target.numerator//target.denominator).bit_length()
    assert 2*r < 2**power and target < 2**power and 101*grid.sigma < 100
    return power

def sample(grid, curve):
    """Direct exact inertia on the original matrices at two rational parameters."""
    n = grid.n
    exponent = {1: 6, 2: 32}[grid.a]
    for sign in (1, -1):
        t = F(sign, 2**exponent)
        matrix = grid.pencil(evaluate(curve, t))
        improved = inertia(matrix)
        shorter = inertia(grid.pencil(evaluate(curve, t, truncate=True)))
        assert improved == (1, 0, n-1) and shorter[0] >= 2
        for percent in (99, 101):
            shift = F(percent, 100)*grid.sigma*t**grid.degree
            shifted = [[v-shift if i == j else v for j, v in enumerate(row)]
                       for i, row in enumerate(matrix)]
            signs = inertia(shifted)
            if percent < 100:
                assert signs == improved
            else:
                assert signs[0] >= 2
        print(f"  t={t}: full {improved}, degree D-1 {shorter}; "
              "0.99 < lambda_2/(sigma*t^D) < 1.01.")


def verify(a):
    grid = Grid(a)
    grid.wiring()
    affine_check(grid)
    curve = grid.curve()
    exponent = small_radius(grid, curve)
    print(f"a={a}: n={grid.n}, D={grid.degree}, sigma={grid.sigma}. "
          f"All-small-t 1% bound for 0<|t|<=2^-{exponent}.")
    if a <= 2:
        sample(grid, curve)
    else:
        print("  Formal series + norm bound only on the arc (origin inertia checked).")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions; do not use -O.")
    parser = ArgumentParser(description="Exact product-grid checks")
    parser.add_argument("a", type=int, nargs="?", choices=(1, 2, 3))
    args = parser.parse_args()
    for side in ((args.a,) if args.a else (1, 2, 3)):
        verify(side)
