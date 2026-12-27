"""Exact wiring, Taylor jets and inertia certificates for layers.md.

    python -B layers.py

Use Layers(r, s, d, compact=False) to retain empty internal states. Grid
rows and columns start at zero. Variables in Python start at x[0] = x_1.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product

if __package__:
    from .tree import inertia
else:
    from tree import inertia


def add_product(out, p, q, limit):
    """Accumulate a product of sparse series modulo t**(limit+1)."""
    for a, u in p.items():
        for b, v in q.items():
            if a+b <= limit:
                out[a+b] = out.get(a+b, 0) + u*v


class Layers:
    def __init__(self, r, s, d, compact=True):
        if any(type(v) is not int or v <= 0 for v in (r, s, d)) or d < 2:
            raise ValueError("Need positive integers r,s and integer d >= 2")
        self.r, self.s, self.d, self.m = r, s, d, r*s
        self.cells = [(i, j) for i in range(r) for j in range(s-1, -1, -1)]
        self.degree = d**self.m
        labels = [[i for i, j in self.cells]]
        for t in range(1, d):
            labels.append([(d-t)*i+t*j for i, j in self.cells])
        labels.append([j for i, j in self.cells])
        self.states = [sorted(set(row)) if compact else list(range(max(row)+1))
                       for row in labels]
        indices = [{h: p for p, h in enumerate(row)} for row in self.states]
        self.arcs = []
        for t in range(d):
            arcs = [(indices[t][u], indices[t+1][v])
                    for u, v in zip(labels[t], labels[t+1])]
            assert len(set(arcs)) == self.m
            self.arcs.append(arcs)
        self.widths = tuple(len(row) for row in self.states[1:-1])
        self.w = sum(self.widths)
        self.n = r+s+2*self.w

    def check_paths(self):
        """For each output, count all walks that use no later variable.

        No monomial expansion. At each step independently check that the
        target state is the smallest reachable state, reached only once.
        Its unique prefix is the repeated use of the target variable.
        """
        for k, (i, j) in enumerate(self.cells):
            counts = {i: 1}
            for t, arcs in enumerate(self.arcs, 1):
                following = Counter()
                for u, v in arcs[:k+1]:
                    if u in counts:
                        following[v] += counts[u]
                target = min(following)
                label = j if t == self.d else (self.d-t)*i+t*j
                assert self.states[t][target] == label and following[target] == 1
                counts = following
            assert counts[j] == 1

    def paths(self):
        """Enumerate actual paths only for small certificates."""
        routes = {(i, i): [()] for i in range(self.r)}
        for arcs in self.arcs:
            next_routes = {}
            for p, (u, v) in enumerate(arcs):
                for i in range(self.r):
                    for path in routes.get((i, u), []):
                        next_routes.setdefault((i, v), []).append(path+(p,))
            routes = next_routes
        return [routes[edge] for edge in self.cells]

    def polynomial_product(self, x):
        """Compute L_1 ... L_d over the ring of truncated integer series."""
        accumulated = [{i: {0: 1}} for i in range(self.r)]
        for arcs in self.arcs:
            for i in range(self.r):
                row = accumulated[i]
                following = {}
                for p, (u, v) in enumerate(arcs):
                    if u in row:
                        out = following.setdefault(v, {})
                        add_product(out, row[u], x[p], self.degree)
                accumulated[i] = following
        return [accumulated[i][j] for i, j in self.cells]

    def series(self):
        """Iterate x=(t, P(x)) modulo t**(D+1); use only for modest D.

        All series have zero constant term; each application gains at least
        d-1 correct orders, so the truncated fixed point is unique.
        """
        x = [{1: 1}] + [{} for _ in self.cells]
        for _ in range(self.degree+1):
            next_x = [{1: 1}] + self.polynomial_product(x)
            if next_x == x:
                return x
            x = next_x
        raise AssertionError("No fixed point within the formal bound")

    def matrix(self, x, level=7):
        """Full affine matrix. The pivot is [[0,K^T],[K,0]], K=I-N.

        N contains L_2,...,L_{d-1} in consecutive blocks above the diagonal.
        The series K^{-1}=I+N+... connects L_1 on the left to L_d on the
        right through the top-right block of the inverse pivot.
        """
        if len(x) != self.m+1:
            raise ValueError("Need rs+1 entries, ending with z")
        w, n = self.w, self.n
        out = [[F(0)]*n for _ in range(n)]

        def place(i, j, value):
            out[i][j] = out[j][i] = F(value)

        for k in range(w):
            place(k, w+k, 1)
        for i in range(2*w, n):
            place(i, i, F(x[-1])/2)
        for p, (i, j) in enumerate(self.cells):
            place(2*w+i, 2*w+self.r+j, x[p+1])
        for t, arcs in enumerate(self.arcs):
            first = t == 0
            last = t == self.d-1
            left = 2*w if first else w+sum(self.widths[:t-1])
            right = 2*w+self.r if last else sum(self.widths[:t])
            for p, (u, v) in enumerate(arcs):
                place(left+u, right+v, x[p] if first or last else -x[p])
        for i in range(n):
            out[i][i] += level
        return out


def shifted(matrix, target):
    out = [row[:] for row in matrix]
    for i, row in enumerate(out):
        row[i] -= target
    return out


def check_schur(net, routes):
    """Eliminate actual pivot pairs; compare all entries with path sums."""
    w = net.w
    x = [F((-1)**i*(i+1), i+3) for i in range(net.m+1)]
    a = net.matrix(x, level=0)
    remaining = list(range(net.n))
    for k in range(w):
        p, q = k, w+k
        assert a[p][p] == a[q][q] == 0 and a[p][q] == a[q][p] == 1
        remaining.remove(p)
        remaining.remove(q)
        for i in remaining:
            for j in remaining:
                a[i][j] -= a[i][p]*a[q][j]+a[i][q]*a[p][j]
    residual = [[F(0)]*(net.r+net.s) for _ in remaining]
    for i, row in enumerate(residual):
        row[i] = x[-1]/2
    for k, (i, j) in enumerate(net.cells):
        value = x[k+1]
        for path in routes[k]:
            term = F(1)
            for p in path:
                term *= x[p]
            value -= term
        residual[i][net.r+j] = residual[net.r+j][i] = value
    assert [[a[i][j] for j in remaining] for i in remaining] == residual


def check_series(net, x, routes):
    """Recompute the Taylor residuals path by path, including multiplicity."""
    for k, paths in enumerate(routes):
        assert paths.count((k,)*net.d) == 1
        assert all(max(path) > k for path in paths if path != (k,)*net.d)
        total = {}
        for path in paths:
            term = {0: 1}
            for p in path:
                updated = {}
                add_product(updated, term, x[p], net.degree)
                term = updated
            for degree, value in term.items():
                total[degree] = total.get(degree, 0)+value
        assert total == x[k+1]
        assert min(total) == net.d**(k+1) and total[min(total)] == 1
    assert x[-1] == {net.degree: 1}


def evaluate(x, t):
    return [sum(c*t**d for d, c in row.items()) for row in x]


def polynomial_text(row):
    return " + ".join(("" if c == 1 else f"{c}*") + ("t" if d == 1 else f"t^{d}")
                      for d, c in sorted(row.items()))


def certificate(net, expected):
    net.check_paths()
    routes = net.paths()
    check_schur(net, routes)
    coeff = net.series()
    check_series(net, coeff, routes)
    assert coeff == expected
    w, h, d = net.w, net.r+net.s, net.degree
    print(f"r={net.r}, s={net.s}, d={net.d}: widths={net.widths}, "
          f"n={net.n}, j={w+1}, D={d}, paths={sum(map(len, routes))}")
    for p, row in enumerate(coeff, 1):
        print(f"  x_{p} = {polynomial_text(row)}")
    origin = net.matrix([0]*(net.m+1))
    assert inertia(shifted(origin, 7)) == (w, h, w)
    for t in (F(1, 4), -F(1, 4)):
        x = evaluate(coeff, t)
        matrix = net.matrix(x)
        wanted = (w, 0, w+h) if x[-1] > 0 else (w+h, 0, w)
        assert x[-1] == t**d
        assert inertia(shifted(matrix, 7)) == wanted
        assert inertia(shifted(matrix, 7+F(1, 2**(2*d+2)))) == wanted
        print(f"  t={t}: inertia at 7 and 7+2^-{2*d+2}: {wanted}")
        shorter = net.matrix(x[:-1]+[0])
        k = min(net.r, net.s)
        assert inertia(shifted(shorter, 7)) == (w+k, h-2*k, w+k)
    if (net.r, net.s, net.d) == (2, 3, 3):
        # The certificate is local: increasing t need not preserve the gain.
        larger = net.matrix(evaluate(coeff, F(1, 2)))
        assert inertia(shifted(larger, 7)) == (12, 0, 15)


def check():
    for r, s, d in product(range(1, 9), range(1, 9), range(2, 13)):
        Layers(r, s, d).check_paths()
    print("No earlier-only cross terms for 1 <= r,s <= 8, 2 <= d <= 12.")
    quartic = [
        {1: 1}, {4: 1},
        {16: 1, 130: 1, 196: 2, 244: 8},
        {64: 1, 130: 1, 178: 4, 196: 2, 244: 16},
        {256: 1},
    ]
    cubic = [
        {1: 1}, {3: 1}, {9: 1},
        {27: 1, 487: 1, 651: 6},
        {81: 1, 245: 1, 409: 3, 541: 3, 573: 12, 705: 27},
        {243: 1, 407: 3, 571: 12, 703: 9},
        {729: 1},
    ]
    certificate(Layers(2, 2, 4), quartic)
    certificate(Layers(2, 2, 4, compact=False), quartic)
    certificate(Layers(2, 3, 3), cubic)


if __name__ == "__main__":
    check()
