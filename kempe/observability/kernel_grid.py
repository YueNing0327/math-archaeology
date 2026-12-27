"""Exact small instances of a one-negative-pivot grid with prescribed nullity.

  python -B kempe/observability/kernel_grid.py

The auxiliary Z is NOT an argument of the final pencil. Its entries are
row-major, with zero-based indices. The independent parameters of the pencil
are t, s, w, the multipliers for F (not the x_1 multiplier) and the upper
triangle of a traceless symmetric H, omitting one diagonal. Python 3.11+.
"""
from fractions import Fraction as F
from itertools import product

if __package__:
    from .tree import inertia
else:
    from tree import inertia


def zeros(n, m):
    return [[F(0)]*m for _ in range(n)]


def transpose(matrix):
    return list(map(list, zip(*matrix)))


def pairs(n):
    return ((i, j) for i in range(n) for j in range(i, n))


def sparse(matrix):
    return [[(j, x) for j, x in enumerate(row) if x] for row in matrix]


def apply(rows, vector):
    return [sum((v*vector[i] for i, v in row), F(0)) for row in rows]


def inverse_and_determinant(matrix):
    n = len(matrix)
    work = [row[:]+[F(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    det = F(1)
    for j in range(n):
        pivot = next(i for i in range(j, n) if work[i][j])
        if pivot != j:
            work[j], work[pivot] = work[pivot], work[j]
            det *= -1
        value = work[j][j]
        det *= value
        work[j] = [x/value for x in work[j]]
        for i, row in enumerate(work):
            if i != j and row[j]:
                work[i] = [x-y*row[j] for x, y in zip(row, work[j])]
    assert all(line[:n] == [int(i == j) for j in range(n)] for i, line in enumerate(work))
    return [line[n:] for line in work], det


def conv(a, i, b, j, k):
    """Degree k of two series with zero constant terms, stored by degree."""
    return sum((a[r][i]*b[k-r][j] for r in range(1, k)
                if a[r][i] and b[k-r][j]), F(0))


class Grid:
    def __init__(self, a, layers):
        self.a, self.layers = a, layers
        self.c, self.m = c, m = 2*a-1, layers*a*a
        self.p = p = layers*(11*a-2)+2
        self.n, self.size, self.degree = p+c+3, p*c, 2**(m+1)
        self.cells = list(product(range(a), repeat=2))
        self.groups, self.diagonal = [], []
        for _ in range(layers):
            starts = []
            # U, V, V^T, Y, C, D, D^T, G, diag(G)
            for length, weight in zip((a, a, c, a, a, a, c, a, a),
                                      (2, 1, 1, F(1,2), 1, F(1,2), F(1,2), 4, 4)):
                starts.append(len(self.diagonal))
                self.diagonal += [F(weight)]*length
            self.groups.append(starts)
        self.diagonal += [F(2), F(23, 4)]
        assert len(self.diagonal) == p
        self.signal = [(p-2)*c]
        for layer, group in enumerate(self.groups):
            for i, j in self.cells:
                if layer == i == j == 0:
                    # x_1 is read in the penultimate row, not the first U.
                    continue
                self.signal.append((group[0]+i)*c+j-i+a-1)
        self.signal.append((p-1)*c)
        assert len(set(self.signal)) == len(self.signal) == m+1

        # Pattern map: each occupied entry is a fixed multiple of exactly one
        # independent representative (possibly itself). Others are forced zero.
        wiring = {}
        ell = 0
        for u, v, vt, y, left, right, rt, g, gd in self.groups:
            for i, j in self.cells:
                color = j-i+a-1
                for row, col in ((u+i, color), (v+j, color), (vt+color, j)):
                    assert row*c+col not in wiring
                    wiring[row*c+col] = (self.signal[ell], 1)
                wiring[(y+i)*c+j] = (self.signal[ell+1], 2)
                ell += 1
            for i, j in product(range(a), range(c)):
                for start in (left, right):
                    r = (start+i)*c+j
                    wiring[r] = (r, 1)
                wiring[(rt+j)*c+i] = ((right+i)*c+j, 1)
            for i, j in pairs(a):
                r = (g+i)*c+j
                wiring[r] = (r, 1)
                if i == j:
                    wiring[(gd+i)*c+j] = (r, 1)
        for r in (self.signal[0], self.signal[-1]):
            wiring[r] = (r, 1)
        assert all(wiring[r] == (r, 1) for r, factor in wiring.values())
        self.wiring = wiring

        # Row 0 is the extra equation x_1=t. Rows 1..pc-1 are F.
        # Each term (r,s,c0) in quadratic[h] means c0*(ZZ^T)[r,s].
        self.linear, self.quadratic = [], []
        self.equation([(self.signal[0], 1)])
        for i in range(self.size):
            if i not in wiring:
                self.equation([(i, 1)])
            elif wiring[i] != (i, 1):
                r, factor = wiring[i]
                self.equation([(i, 1), (r, -factor)])
        for u, v, vt, y, left, right, rt, g, gd in self.groups:
            for i, j in product(range(a), range(c)):
                self.equation([((left+i)*c+j, 1), ((u+i)*c+j, -1)],
                              [(y+i, vt+j, F(1,2)), (y+i, rt+j, F(1,2))])
                self.equation([((right+i)*c+j, 1), ((v+i)*c+j, -1)],
                              [(g+i, vt+j, 1), (g+i, rt+j, 1)])
            for i, j in pairs(a):
                self.equation([((g+i)*c+j, 1), ((g+j)*c+i, 1)],
                              [(r+i, s+j, F(-1,4)) for r, s in product((v, right), repeat=2)])
            for i, j in self.cells:
                self.equation([((y+i)*c+j, 1)],
                              [(u+i, v+j, F(-1,2)), (u+i, right+j, F(-1,2)), (y+i, g+j, 1)])
        assert len(self.linear) == self.size
        self.monomials = [(h, r*c+j, s*c+j, factor)
                          for h, terms in enumerate(self.quadratic)
                          for r, s, factor in terms for j in range(c)]

    def equation(self, linear, quadratic=()):
        self.linear.append([(i, F(v)) for i, v in linear])
        self.quadratic.append([(r, s, F(v)) for r, s, v in quadratic])

    def jacobian(self):
        J = zeros(self.size, self.size)
        for row, terms in zip(J, self.linear):
            for i, value in terms:
                row[i] += value
        inverse, det = inverse_and_determinant(J)
        assert abs(det) == 2**(self.m+self.a*self.layers)
        return sparse(inverse), sparse(transpose(inverse))

    def check_wiring(self):
        a, c = self.a, self.c
        for layer, group in enumerate(self.groups):
            u, v = group[:2]
            for cell, (i, j) in enumerate(self.cells):
                ell = layer*a*a+cell
                terms = []
                for color in range(c):
                    left = self.wiring.get((u+i)*c+color)
                    right = self.wiring.get((v+j)*c+color)
                    if left and right:
                        terms.append((self.signal.index(left[0]), self.signal.index(right[0])))
                assert terms.count((ell, ell)) == 1
                assert all(max(pair) > ell or pair == (ell, ell) for pair in terms)

    def coefficients(self, t, s, multipliers):
        """Assemble P and B from the actual residual equations in ambient Z."""
        c = self.c
        P = zeros(self.p, self.p)
        for i, v in enumerate(self.diagonal):
            P[i][i] = v
        B = [F(0)]*self.size
        B[self.signal[0]], B[self.signal[-1]] = 8*t, -s
        assert len(multipliers) == self.size-1
        for h, mu in enumerate(multipliers, 1):
            for i, v in self.linear[h]:
                B[i] -= mu*v
            for i, j, v in self.quadratic[h]:
                P[i][j] += mu*v
                P[j][i] += mu*v
        return P, [B[i:i+c] for i in range(0, self.size, c)]

    def pencil(self, point):
        t, s, w, mu, H = point
        P, B = self.coefficients(t, s, mu)
        assert H == transpose(H) and sum(row[i] for i, row in enumerate(H)) == 0
        out = zeros(self.n, self.n)
        start = self.p+1
        out[0][0] = F(-1, 8)
        out[0][start] = out[start][0] = t
        for i in range(self.p):
            out[1+i][1:start] = P[i]
            for j in range(self.c):
                out[1+i][start+j] = out[start+j][1+i] = B[i][j]
        for i in range(self.c):
            out[start+i][start:start+self.c] = H[i]
            out[start+i][start+i] -= F(w, self.c)
        out[-2][-2] = F(1)
        out[-1][-2] = out[-2][-1] = s
        out[-1][-1] = w
        assert out == transpose(out)
        return out

    def test_off_branch(self):
        """Nonzero residuals: independently check the energy and multiplier signs."""
        t, s = F(1, 2), F(-3, 4)
        c, a = self.c, self.a
        Z = [F(0)]*self.size
        for i, (rep, factor) in self.wiring.items():
            Z[i] = factor*F((2*rep+3)*(-1)**rep, rep+5)
        mu = [F((-1)**h, h+2) for h in range(1, self.size)]
        residuals = apply(self.linear, Z)
        for h, i, j, factor in self.monomials:
            residuals[h] += factor*Z[i]*Z[j]
        energy = sum(self.diagonal[i//c]*z*z for i, z in enumerate(Z))
        P, B = self.coefficients(t, s, mu)
        value = sum(P[i][j]*Z[i*c+k]*Z[j*c+k] for i in range(self.p)
                    for j in range(self.p) if P[i][j] for k in range(c))
        value -= 2*sum(B[i][j]*Z[i*c+j] for i, j in product(range(self.p), range(c)))
        assert value == (energy-16*t*Z[self.signal[0]]+2*s*Z[self.signal[-1]]
                         +2*sum(u*v for u, v in zip(mu, residuals[1:], strict=True)))
        # A separate rectangular-matrix identity, without assuming F=0.
        # C-U+YW, D-V+2GW, G+G^T-WW^T, Y-UW^T+YG^T.
        def block(r, width):
            return [Z[(r+i)*c:(r+i)*c+width] for i in range(a)]
        total = F(0)
        for u, v, _, y, left, right, _, g, _ in self.groups:
            U, V, C, D = (block(r, c) for r in (u, v, left, right))
            Y, G = block(y, a), block(g, a)
            W = [[(V[i][j]+D[i][j])/2 for j in range(c)] for i in range(a)]
            for i, j in product(range(a), range(c)):
                yw = sum(Y[i][h]*W[h][j] for h in range(a))
                gw = sum(G[i][h]*W[h][j] for h in range(a))
                total += (C[i][j]-U[i][j]+yw)*(C[i][j]+U[i][j]-yw)
                total += 2*(D[i][j]-V[i][j]+2*gw)*W[i][j]
            for i, j in self.cells:
                ey = Y[i][j]-sum(U[i][h]*W[j][h] for h in range(c))
                ey += sum(Y[i][h]*G[j][h] for h in range(a))
                eg = G[i][j]+G[j][i]-sum(W[i][h]*W[j][h] for h in range(c))
                total += 2*Y[i][j]*ey
                total += (4*G[i][j]-sum(Y[h][i]*Y[h][j] for h in range(a)))*eg
        assert total == energy-8*Z[self.signal[0]]**2+Z[self.signal[-1]]**2/4

    def curve(self):
        """Formal recursion through T, solving the primal then transposed systems."""
        T, c, r = self.degree, self.c, self.size
        jac, dual = self.jacobian()
        Z, multipliers = zeros(T+1, r), zeros(T+1, r)
        for k in range(1, T+1):
            rhs = [F(0)]*r
            rhs[0] = F(k == 1)
            for h, i, j, value in self.monomials:
                rhs[h] -= value*conv(Z, i, Z, j, k)
            Z[k] = apply(jac, rhs)
            assert apply(self.linear, Z[k]) == rhs
        for ell, index in enumerate(self.signal):
            lead = next((k, row[index]) for k, row in enumerate(Z) if row[index])
            assert lead == (2**ell, F(2, 2**(2**ell)))
        # Y(I+G^T)^2=UV^T independently, as formal series.
        for u, v, _, y, _, _, _, g, _ in self.groups:
            for i in range(self.a):
                previous = [[Z[k][(y+i)*c+h] for h in range(self.a)] for k in range(T+1)]
                for _ in range(2):
                    updated = [row[:] for row in previous]
                    for k in range(1, T+1):
                        for col in range(self.a):
                            updated[k][col] += sum(conv(previous, h, Z, (g+col)*c+h, k)
                                                   for h in range(col, self.a))
                    previous = updated
                for k, j in product(range(1, T+1), range(self.a)):
                    assert previous[k][j] == sum(conv(Z, (u+i)*c+h, Z, (v+j)*c+h, k)
                                                  for h in range(c))
        s_index, x_index = self.signal[-1], self.signal[0]
        B = zeros(T+1, r)
        V = [line[:] for line in Z]
        P = []
        curve = []
        for k in range(T+1):
            t, s = F(k == 1), Z[k][s_index]
            z2 = conv(Z, s_index, Z, s_index, k)
            assert z2 == (F(2, 2**(T//2))**2 if k == T else 0)
            w = F(3, 2)*z2
            assert sum(self.diagonal[i//c]*conv(Z, i, Z, i, k)
                       for i in range(r)) == 8*int(k == 2)-z2/4
            rhs = [-self.diagonal[i//c]*value for i, value in enumerate(Z[k])]
            rhs[x_index] += 8*t
            rhs[s_index] -= s
            for h, i, j, factor in self.monomials:
                rhs[i] -= factor*conv(multipliers, h, Z, j, k)
                rhs[j] -= factor*conv(multipliers, h, Z, i, k)
            multipliers[k] = apply(dual, rhs)
            lagrange = multipliers[k][0]
            # The derivative of the objective, not its half-gradient, is
            # 3/2 z z' along the exact branch with t,s held fixed at the point.
            zz_prime = sum(i*Z[i][s_index]*Z[k+1-i][s_index] for i in range(1, k+1))
            assert -2*lagrange == F(3, 2)*zz_prime
            mu = multipliers[k][1:]
            pk, bk = self.coefficients(t, s, mu)
            if k:
                for i in range(self.p):
                    pk[i][i] -= self.diagonal[i]
            P.append(pk)
            B[k] = sum(bk, [])
            # The x_1 row occurs in no quadratic term. Hence P^-1 B is
            # Z plus (lagrange/2) e_x. Check the full system independently.
            V[k][x_index] += lagrange/2
            for i, h in product(range(self.p), range(c)):
                assert B[k][i*c+h] == sum(P[l][i][j]*V[k-l][j*c+h]
                                           for l in range(k+1) for j in range(self.p)
                                           if P[l][i][j])
            gram = [[sum(conv(B, row*c+i, V, row*c+j, k) for row in range(self.p))
                     for j in range(c)] for i in range(c)]
            gram[0][0] -= 8*int(k == 2)
            assert gram == transpose(gram)
            trace = sum(row[i] for i, row in enumerate(gram))
            assert trace == -F(7, 4)*z2
            H = [line[:] for line in gram]
            for i in range(c):
                H[i][i] -= trace/c
                assert H[i][i]-gram[i][i]-w/c == z2/(4*c)
            curve.append((t, s, w, mu, H))
        return curve


def evaluate(curve, t):
    def value(coefficients):
        result = F(0)
        for coefficient in reversed(coefficients):
            result = t*result+coefficient
        return result

    x, s, w, mu, H = zip(*curve)
    return (value(x), value(s), value(w), list(map(value, zip(*mu))),
            [list(map(value, zip(*rows))) for rows in zip(*H)])


def sample(grid, curve, exponent):
    ratios = []
    for sign in (1, -1):
        t = F(sign, 2**exponent)
        point = evaluate(curve, t)
        matrix = grid.pencil(point)
        full = inertia(matrix)
        shorter = inertia(grid.pencil(evaluate(curve[:-1], t)))
        P, _ = grid.coefficients(point[0], point[1], point[3])
        assert inertia(P) == (0, 0, grid.p)
        assert full == (1, 0, grid.n-1) and shorter[0] >= 2, (full, shorter)
        ratios.append((full, shorter))
    return ratios

def affine_check(grid):
    c = grid.c
    H = [[F(i+j+1, c+3) for j in range(c)] for i in range(c)]
    H[0][0] -= sum(row[i] for i, row in enumerate(H))
    mu = [F((-1)**j, j+2) for j in range(grid.size-1)]

    def point(scale):
        return grid.pencil((scale/3, -scale/2, scale/7,
                            [x*scale for x in mu], [[v*scale for v in row] for row in H]))

    zero, first, double = (point(F(v)) for v in range(3))
    assert all(x+z == 2*y for a, b, c0 in zip(zero, first, double)
               for x, y, z in zip(a, b, c0))


def verify():
    if not __debug__:
        raise RuntimeError("Assertions required; run without -O.")
    for a, layers in product(range(1, 5), range(1, 5)):
        grid = Grid(a, layers)
        grid.check_wiring()
        grid.test_off_branch()
    print("PASS: 16 grid wirings, off-branch energy and multiplier identities.")
    for a, layers, exponent in ((1, 1, 4), (1, 2, 4), (1, 3, 10), (2, 1, 90)):
        grid = Grid(a, layers)
        affine_check(grid)
        curve = grid.curve()
        origin = inertia(grid.pencil(curve[0]))
        assert origin == (1, grid.c+1, grid.p+1)
        samples = sample(grid, curve, exponent)
        assert samples[0] == samples[1]
        full, truncated = samples[0]
        dim = grid.size+grid.c*(grid.c+1)//2+1
        print(f"a={a}, L={layers}, n={grid.n}, parameters={dim}, T={grid.degree}. "
              f"Origin {origin}; t=+/-2^-{exponent}: full {full}, degree T-1 {truncated}.")
        if (a, layers) == (2, 1):
            earlier = inertia(grid.pencil(evaluate(curve, F(1, 2**32))))
            assert earlier == (2, 0, 26)
            print(f"  At t=2^-32 this degree-32 arc still loses: {earlier}.")
    print("PASS: exact Taylor identities and full-pencil inertia in all four examples.")


if __name__ == "__main__":
    verify()
