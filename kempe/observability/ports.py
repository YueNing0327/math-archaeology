"""Exact checks of ports.md (Python 3.11+, standard library only).

    python -B kempe/observability/ports.py

For p=1,d=2 verify the entire pencil. For larger examples eliminate idle
identity coordinates of A, keeping all port coordinates. No floating-point
decisions; these examples do not prove the bound for arbitrary curves.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt

if __package__:
    from .tree import inertia
else:
    from tree import inertia


def zero(n, m):
    return [[F(0)]*m for _ in range(n)]


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def transpose(matrix):
    return list(map(list, zip(*matrix)))


def combine(*terms):
    return [[sum(c*block[i][j] for c, block in terms)
             for j in range(len(row))] for i, row in enumerate(terms[0][1])]


def matmul(left, right):
    cols = transpose(right)
    return [[sum(x*y for x, y in zip(row, col, strict=True)) for col in cols]
            for row in left]


def trace(matrix):
    return sum(row[i] for i, row in enumerate(matrix))


def norm2(matrix):
    return sum(x*x for row in matrix for x in row)


def flatten(parts):
    return [sum(rows, []) for tiling in parts for rows in zip(*tiling, strict=True)]


def symbolic_gram(rows):
    """A row maps an occupied column to (variable index, integer multiplier)."""
    data = Counter()
    for row in rows:
        for i, (u, a) in row.items():
            for j, (v, b) in row.items():
                data[i, j, min(u, v), max(u, v)] += a*b
    return +data, -data


def sparse_values(rows, x):
    return [{j: c*x[u] for j, (u, c) in row.items()} for row in rows]


def gram(rows, cols):
    out = zero(cols, cols)
    for row in rows:
        for i, u in row.items():
            for j, v in row.items():
                out[i][j] += u*v
    return out


def dense(rows, cols):
    return [[row.get(j, F(0)) for j in range(cols)] for row in rows]


def inverse_pd(matrix):
    """Gauss-Jordan with positive pivots to check definiteness."""
    assert matrix == transpose(matrix)
    n = len(matrix)
    out = [r+s for r, s in zip(matrix, eye(n))]
    for i in range(n):
        pivot = out[i][i]
        assert pivot > 0
        out[i] = [v/pivot for v in out[i]]
        for j, row in enumerate(out):
            if j != i and row[i]:
                out[j] = [v-row[i]*u for v, u in zip(row, out[i])]
    assert [r[:n] for r in out] == eye(n)
    return [r[n:] for r in out]


class Ports:
    def __init__(self, p, d):
        assert p >= 1 and d >= 2
        self.p, self.d, self.m = p, d, p*p
        self.degree = 2*d**self.m
        self.cells = [(i, j) for i in range(p) for j in reversed(range(p))]
        b = 1
        while b < d:
            b *= 4
        self.b, self.ell = b, d*p
        self.h = (b+d*(d*d-1))*self.ell
        self.n = (d+1)*self.h+(d**3+5)*p+4
        self.k = 2*p*p+3*p*(p+1)//2+2
        self.alpha, self.q = 8*b*d*d, 8*b*d**3
        self.beta, self.epsilon = F(1, self.q), F(1, 256*self.q)
        states = []
        for t in range(d+1):
            labels = [(d-t)*i+t*j for i, j in self.cells]
            order = sorted(set(labels))
            assert len(order) <= self.ell
            states.append([order.index(x) for x in labels])
        self.layers, self.groups = [], []
        for t in range(d):
            layer = [{} for _ in range(self.ell)]
            for u, (i, j) in enumerate(zip(states[t], states[t+1])):
                assert j not in layer[i]
                layer[i][j] = (u, 1)
            self.layers.append(layer)
            for group in range(d):
                self.groups.append([{j % p: value for j, value in row.items()
                                     if j//p == group} for row in layer])
        self.f = [row for group in self.groups for row in group]
        self.tall = [self.complete(t) for t in range(d)]

    def complete(self, t):
        """Sylvester signs on the first b row blocks; fill all missing groups."""
        p, d, b = self.p, self.d, self.b
        out = []
        for r in range(b):
            for row in self.layers[t]:
                out.append({j: (u, (-1)**((r & (j//p)).bit_count()))
                            for j, (u, _) in row.items()})
        for j in range(d):
            for idx, group in enumerate(self.groups):
                if idx != t*d+j:
                    out.extend({j*p+k: (u, isqrt(b)) for k, (u, _) in row.items()}
                               for row in group)
        return out

    def verify_structure(self):
        p, d, b, ell = self.p, self.d, self.b, self.ell
        assert b//4 < d <= b and isqrt(b)**2 == b
        assert len(self.f) == d**3*p
        g, negative = symbolic_gram(self.f)
        assert not negative
        assert all(u == v for i, j, u, v in g if i == j)
        assert [sum(g[j, j, u, u] for j in range(p)) for u in range(self.m)] == [d]*self.m
        expected = Counter({(r*p+i, r*p+j, u, v): b*w
                            for (i, j, u, v), w in g.items() for r in range(d)})
        for layer, tall in zip(self.layers, self.tall):
            assert len(tall) == self.h and tall[:ell] == layer
            actual, negative = symbolic_gram(tall)
            assert not negative and actual == expected
        # Only the path using this variable d times has no later variable.
        for u, (i, j) in enumerate(self.cells):
            counts = Counter({i: 1})
            for layer in self.layers:
                nxt = Counter()
                for k, count in counts.items():
                    for col, (v, _) in layer[k].items():
                        if v <= u:
                            nxt[col] += count
                counts = nxt
            assert counts[j] == 1
        assert self.n == (d+1)*self.h+2*p+len(self.f)+p+2*p+2+2
        assert self.k == 2+2*p*p+3*sum(range(1, p+1))
        assert self.n <= 4*p*d**5 and self.k <= 7*p*p

    def transfer(self, x, g, compact=True):
        """A, C, D with and without eliminating the idle h-ell coordinates.

        The discarded unit coordinates only meet the next layer. Therefore
        their exact Schur update is minus the Gram of the tall matrix tail.
        """
        p, d, ell = self.p, self.d, self.ell
        width = ell if compact else self.h
        size = (d+1)*width
        A = eye(size)
        C, D = zero(size, p), zero(size, p)
        for i in range(p):
            D[i][i] = C[d*width+i][i] = F(1)
        for step, table in enumerate(self.tall):
            values = sparse_values(table, x)
            base = (step+1)*width
            for i, row in enumerate(values[:width]):
                for j, z in row.items():
                    A[base+j][base-width+i] = A[base-width+i][base+j] = -z
            update = gram(values[width:], ell)
            for i, j in product(range(ell), repeat=2):
                if i//p == j//p:
                    A[base+i][base+j] += self.b*g[i % p][j % p]
                A[base+i][base+j] -= update[i][j]
        return A, C, D

    def matrices(self, point):
        x, B, U, G, Z, w = point
        p = self.p
        E = zero(p, p)
        for v, (i, j) in zip(x[1:], self.cells, strict=True):
            E[j][i] = v
        A, C, D = self.transfer(x, G, compact=False)
        V = combine((1, C), (-1, matmul(D, transpose(B))))
        gamma0 = p-trace(U)-self.alpha*trace(G)-(2+self.beta)*trace(Z)-w
        blocks = [flatten([[A, V, D], [transpose(V), U, E],
                           [transpose(D), transpose(E), combine((2, eye(p)))]]),
                  flatten([[eye(p), B], [transpose(B), Z]]),
                  [[-F(1, self.q), x[0]], [x[0], gamma0]],
                  [[1/(self.q-self.epsilon), x[-1]], [x[-1], w]]]
        f = dense(sparse_values(self.f, x), p)
        blocks.insert(1, flatten([[eye(len(f)), f], [transpose(f), G]]))
        return blocks

    def statistics(self, point):
        """Direct exact small Schur complement and the complete trace identity."""
        x, B, U, G, Z, w = point
        p, d, ell = self.p, self.d, self.ell
        E = zero(p, p)
        for v, (i, j) in zip(x[1:], self.cells, strict=True):
            E[j][i] = v
        gram_f = gram(sparse_values(self.f, x), p)
        assert trace(gram_f) == d*sum(v*v for v in x[:-1])
        sg = combine((1, G), (-1, gram_f))
        sz = combine((1, Z), (-1, matmul(transpose(B), B)))
        alpha, beta, q = self.alpha, self.beta, self.q
        gamma = q*x[0]**2-trace(U)+p-alpha*trace(G)-(2+beta)*trace(Z)-w
        delta = w-(q-self.epsilon)*x[-1]**2
        A, C, D = self.transfer(x, G)
        # Independent reduced A from the small L layers and the Gram slack.
        path = eye(ell)
        for step, layer in enumerate(self.layers):
            L = dense(sparse_values(layer, x), ell)
            path = matmul(path, L)
            diag = combine((1, eye(ell)), (1, matmul(transpose(L), L)))
            base = (step+1)*ell
            for i, j in product(range(ell), repeat=2):
                if i//p == j//p:
                    diag[i][j] += self.b*sg[i % p][j % p]
                assert A[base+i][base+j] == diag[i][j]
                assert A[base-ell+i][base+j] == -L[i][j]
        exact_A = self.transfer(x, gram_f)[0]
        exact_inverse = inverse_pd(exact_A)
        assert trace(A)-trace(exact_A) == self.b*d*d*trace(sg)
        assert matmul(transpose(C), matmul(exact_inverse, C)) == eye(p)
        port = matmul(transpose(C), matmul(exact_inverse, D))
        assert port == [row[:p] for row in transpose(path)[:p]]
        inverse = inverse_pd(A)
        delta_block = combine((1, eye(p)), (-1, matmul(transpose(C), matmul(inverse, C))))
        top = combine((1, C), (-1, matmul(D, transpose(B))))
        ports = [u+v for u, v in zip(top, D)]
        lower = flatten([[U, E], [transpose(E), combine((2, eye(p)))]])
        schur = combine((1, lower), (-1, matmul(transpose(ports), matmul(inverse, ports))))
        left = [i+j for i, j in zip(eye(p), B)]
        R = matmul(left, matmul(schur, transpose(left)))
        assert R == combine((1, U), (-1, eye(p)), (1, matmul(E, transpose(B))),
                            (1, matmul(B, transpose(E))), (2, matmul(B, transpose(B))),
                            (1, delta_block))
        off = matmul(left, [line[p:] for line in schur])
        through = matmul(transpose(C), matmul(inverse, D))
        assert off == combine((1, E), (2, B), (-1, through))
        assert [row[p:] for row in schur[p:]] == combine(
            (2, eye(p)), (-1, matmul(transpose(D), matmul(inverse, D))))
        total = (trace(R)+alpha*trace(sg)+(2+beta)*trace(sz)
                 +beta*norm2(combine((1, B), (-q, E)))+gamma+delta)
        assert total == self.epsilon*x[-1]**2 + trace(delta_block)
        if inertia(sg)[0] == 0:
            assert inertia(delta_block)[0] == 0
            bound = 4*self.b*d*d*trace(sg)
            assert trace(delta_block) <= bound
            assert norm2(combine((1, through), (-1, port))) <= bound**2
        counts = [inertia(block) for block in (schur, sg, sz, [[gamma]], [[delta]])]
        neg, null, pos = map(sum, zip(*counts))
        assert neg+null+pos == 4*p+2
        return 1+neg, null, self.n-1-neg-null

    def arc(self):
        """Compute the degree D jet; E stores successors transposed."""
        p, q, eps, D = self.p, self.q, self.epsilon, self.degree
        x = [{1: F(1)}]+[{} for _ in self.cells]
        for _ in range(D+1):
            rows = [{i: {0: F(1)}} for i in range(p)]
            for layer in self.layers:
                for i in range(p):
                    step = {}
                    for vertex, series in rows[i].items():
                        for col, (u, _) in layer[vertex].items():
                            add_product(step.setdefault(col, {}), series, x[u], D)
                    rows[i] = step
            new = [x[0]]+[{k: value/(1+2*q) for k, value in rows[i][j].items()}
                          for i, j in self.cells]
            if new == x:
                break
            x = new
        else:
            raise AssertionError("The branch did not stabilize through degree D")
        leading = F(1)
        for u, poly in enumerate(x):
            assert min(poly) == self.d**u and poly[min(poly)] == leading
            leading = leading**self.d/(1+2*q)
        E = [[{} for _ in range(p)] for _ in range(p)]
        for series, (i, j) in zip(x[1:], self.cells, strict=True):
            E[j][i] = series
        B = [[scaled(q, s) for s in row] for row in E]
        z2 = x[-1][D//2]**2
        eta = {D: eps*z2/(4*p*(self.alpha+3+self.beta))}
        w = {D: (q-eps/2)*z2}
        G = [[dict(eta) if i == j else {} for j in range(p)] for i in range(p)]
        U = [[{0: F(1), **eta} if i == j else {} for j in range(p)] for i in range(p)]
        Z = [[dict(eta) if i == j else {} for j in range(p)] for i in range(p)]
        for row in self.f:
            for i, (u, _) in row.items():
                for j, (v, _) in row.items():
                    add_product(G[i][j], x[u], x[v], D)
        for i, j, k in product(range(p), repeat=3):
            add_product(Z[i][j], B[k][i], B[k][j], D)
            add_product(U[i][j], E[i][k], E[j][k], D, -2*q*(1+q))
        for matrix in (U, G, Z):
            assert matrix == transpose(matrix)
        assert set(w) == {D}
        return x, B, U, G, Z, w


def add_product(out, a, b, cap, scale=1):
    for i, u in a.items():
        for j, v in b.items():
            if i+j <= cap:
                out[i+j] = out.get(i+j, 0)+scale*u*v


def scaled(c, poly):
    return {i: c*v for i, v in poly.items()}


def evaluate(curve, t, degree):
    def value(poly):
        return sum((c*t**i for i, c in poly.items() if i <= degree), F(0))
    x, *blocks, w = curve
    return ([value(v) for v in x],
            *([[value(s) for s in row] for row in b] for b in blocks), value(w))


def verify(p, d, exponent):
    ports = Ports(p, d)
    ports.verify_structure()
    n, degree = ports.n, ports.degree
    curve = ports.arc()
    origin = evaluate(curve, F(0), degree)
    reference = (1, 3*p+2, n-3*p-3)
    assert ports.statistics(origin) == reference
    print(f"p={p} d={d} n={n} parameters={ports.k} degree={degree}, "
          f"reduced A: {(d+1)*ports.ell}, origin {reference}")
    for sign in (1, -1):
        t = F(sign, 2**exponent)
        point = evaluate(curve, t, degree)
        shorter = evaluate(curve, t, degree-1)
        full = ports.statistics(point)
        truncated = ports.statistics(shorter)
        print(f"  t={t}: degree D {full}; degree D-1 {truncated}")
        assert full == (1, 0, n-1) and truncated[0] >= 2
        if (p, d) == (1, 2):
            for data, expected in ((origin, reference), (point, full), (shorter, truncated)):
                assert direct(ports, data) == expected
    if (p, d) == (2, 2):
        # The improvement is local: even 2^-40 can be too large.
        early = ports.statistics(evaluate(curve, F(1, 2**40), degree))
        print(f"  At t=2^-40, the same D-jet has inertia {early}.")
        assert early == (2, 0, n-2)
    generic = test_point(ports)
    check = ports.statistics(generic)
    if (p, d) == (1, 2):
        assert direct(ports, generic) == check
        print("  Uncompressed pencil: affine identity and inertia agree at all points.")


def test_point(ports):
    """An exact asymmetric test off the arc, including a nondiagonal Gram slack."""
    p = ports.p
    x = [F((-1)**i*(i+1), 1000*ports.m) for i in range(ports.m+1)]
    B = [[F(2*i-j+3, 600) for j in range(p)] for i in range(p)]
    U = [[F(i == j)+F((i+2)*(j+2), 3600) for j in range(p)] for i in range(p)]
    G = [[F((i+1)*(j+1)+int(i == j), 1200) for j in range(p)] for i in range(p)]
    Z = [[F(5-i-j+int(i == j), 3000) for j in range(p)] for i in range(p)]
    assert B[0][0] != ports.q*x[1+ports.cells.index((0, 0))]
    assert inertia(combine((1, G), (-1, gram(sparse_values(ports.f, x), p)))) == (0, 0, p)
    return x, B, U, G, Z, F(2, 361)


def direct(ports, point):
    x, B, U, G, Z, w = point
    p = ports.p
    blocks = ports.matrices(point)
    origin = ports.matrices(([0]*len(x), zero(p, p), eye(p), zero(p, p), zero(p, p), 0))
    double = ports.matrices(([2*v for v in x], combine((2, B)),
                             combine((2, U), (-1, eye(p))), combine((2, G)), combine((2, Z)),
                             2*w))
    assert sum(map(len, blocks)) == ports.n
    for a, b, c in zip(blocks, origin, double):
        assert a == transpose(a)
        assert combine((2, a)) == combine((1, b), (1, c))
    return tuple(map(sum, zip(*(inertia(block) for block in blocks))))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions; do not use -O.")
    for p0, d0 in product(range(1, 5), range(2, 8)):
        Ports(p0, d0).verify_structure()
    print("PASS: 24 symbolic wiring, Gram-completion, trace and dimension checks.")
    for case in ((1, 2, 5), (2, 2, 60), (2, 3, 7)):
        verify(*case)
