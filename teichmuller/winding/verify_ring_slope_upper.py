"""Exact upper certificates for MZV depths. See ring-slope-upper.md.

Standard library only. Lifts in depths 1, 2, 3 and depth-two kernels are
computed over Q. For the independence test we use evaluations mod a prime.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from math import comb, gcd, isqrt
from random import Random
import argparse

import verify_ring_edge_span as span

P = 1000003


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def reduction(q):
    return q.numerator * pow(q.denominator, -1, P) % P


def echelon(rows):
    # Integer linear system; key -1 is the constant term.
    pivots = {}
    for row in rows:
        while row:
            j = max(row)
            require(j >= 0, "inconsistent system")
            if j not in pivots:
                pivots[j] = row
                break
            base = pivots[j]
            g = gcd(base[j], row[j])
            a, b = base[j]//g, row[j]//g
            z = {k: a*row.get(k, 0)-b*base.get(k, 0) for k in row.keys() | base.keys()}
            common = gcd(*z.values()) or 1
            row = {k: v//common for k, v in z.items() if v}
    return pivots


def solve(pivots, count, free=None):
    v = [Q(k == free) for k in range(count)]+[Q(1)]
    for j, row in sorted(pivots.items()):
        v[j] = -sum((a*v[k] for k, a in row.items() if k != j), Q(0))/row[j]
    return v[:-1]


def lifts(w):
    # Reduced f_1=x^(w-1), f_2=sum_j b_j x^j y^(m-j).
    # Brown (4.20)-(4.21), written in independent variables x, x+y, x+y+z.
    m = w-2
    rows = []
    for j in range(m+1):
        row = defaultdict(int, {-1: 1})
        row[j] += 1
        row[m-j] += 1
        rows.append(row)
        row = {i: (-1)**j*comb(i, j) for i in range(j, m+1)}
        row[j] += 1
        rows.append({k: t for k, t in row.items() if t})
    pivots = echelon(rows)
    require(len(pivots) == m+1, ("depth two", w))
    b = solve(pivots, m+1)
    for row in rows:
        require(sum(v*(b[j] if j >= 0 else 1) for j, v in row.items()) == 0, ("depth two", w))
    if w <= 9:
        for j, q in enumerate(b):
            require(q == span.projection(span.encode((w-j-1, j+1))), ("pair", w, j))
    if w == 3:
        return b, {(0, 0): Q(0)}, 0  # No all-ones word in the free Lie algebra.

    # f_3=sum_{i, j} a_{ij} x^i y^j z^(m-1-i-j).
    n = m-1
    positions = {(i, j): i*(2*n+3-i)//2+j for i in range(n+1) for j in range(n+1-i)}
    require(list(positions.values()) == list(range(len(positions))), "index")
    rows = []
    shuffle = [defaultdict(int) for _ in positions]
    for (i, j), t in positions.items():
        k = n-i-j
        row = defaultdict(int)
        row[t] += 1
        row[positions[j, i]] += 1
        row[positions[j, k]] += 1
        c = b[j]+b[i+j+1]
        rows.append({l: v*c.denominator for l, v in row.items()} |
                    ({-1: c.numerator} if c else {}))
        shuffle[t][t] += 1
        for a in range(i+1):
            coeff = (-1)**a*comb(i, a)
            shuffle[positions[a, i+j-a]][t] += coeff
            for h in range(j+1):
                shuffle[positions[a+h, i-a]][t] += coeff*(-1)**h*comb(j, h)
    rows.extend({k:v for k, v in row.items() if v} for row in shuffle)
    pivots = echelon(rows)
    sol = solve(pivots, len(positions))
    # Check every original equation, not only pivots.
    for row in rows:
        require(sum(v*(sol[j] if j >= 0 else 1) for j, v in row.items()) == 0, ("lift", w))
    if w <= 9:
        for (i, j), t in positions.items():
            word = span.encode((w-2-i-j, j+1, i+1))
            require(sol[t] == span.projection(word), ("triple", w, i, j))
    return b, {p:sol[k] for p, k in positions.items()}, len(positions)-len(pivots)


def quadratic_kernel(w):
    # Compute the true rational kernel on depth two by interpolation at y=1.
    pairs = [(u, w-u) for u in range(3, w//2+1, 2) if 2*u < w]
    def bracket(u, v, x):
        a, b = x**(u-1), x**(v-1)
        return a-b + (1-x)**(u-1)*(b-1)+(1-a)*(1-x)**(v-1)
    rows = []
    for x in range(w-1):
        coeffs = [bracket(u, v, x) for u, v in pairs]
        rows.append({k:v for k, v in enumerate(coeffs) if v})
    pivots = echelon(rows)
    for j in range(len(pairs)):
        if j not in pivots:
            v = solve(pivots, len(pairs), j)
            require(all(not sum(c*v[k] for k, c in row.items()) for row in rows), "periods")
            yield [(u, t, reduction(a)) for (u, t), a in zip(pairs, v) if a]


def dimensions(order):
    # Count indecomposables, including the weight-two generator separately.
    L = [0, 0, 2, 3]
    g = [0]
    for w in range(1, order+1):
        if w >= 4:
            L.append(L[w-2]+L[w-3])
        q, r = divmod(L[w]-sum(i*g[i] for i in range(1, w) if w%i == 0), w)
        require(not r, ("dimension", w))
        g.append(q)
    return g


def basis(order):
    functions = []
    depth = []
    def add(d, f):
        depth.append(d)
        functions.append(cache(f))
        return len(functions)-1
    def action(a, b, y):
        r, s = depth[a], depth[b]
        f, g = functions[a], functions[b]
        total = f(y[:r+1])*g(y[:1]+y[r+1:])
        for i in range(1, s+1):
            total += f(y[i:i+r+1])*(g(y[:i+1]+y[i+r+1:])-g(y[:i]+y[i+r:]))
        return total
    @cache
    def bracket(a, b):
        return add(depth[a]+depth[b], lambda y:(action(a, b, y)-action(b, a, y)) % P)

    def linear(d, pairs):
        return add(d, lambda y:sum(c*functions[i](y) for c, i in pairs) % P)
    def monomial(w):
        return add(1, lambda y:pow(y[1]-y[0], w-1, P))
    def polynomial_2(w, b):
        b = list(map(reduction, b))
        def evaluate(y):
            a, c = y[1]-y[0], y[2]-y[0]
            return sum(t*pow(a, i, P)*pow(c, w-2-i, P) for i, t in enumerate(b)) % P
        return add(2, evaluate)
    def polynomial_3(w, coef):
        terms = [(reduction(q), i, j, w-3-i-j) for (i, j), q in coef.items() if q]
        def evaluate(y):
            powers = []
            for a in y[1:]:
                l = [1]
                for _ in range(w-3):
                    l.append(l[-1]*(a-y[0]) % P)
                powers.append(l)
            x, t, z = powers
            return sum(c*x[i]*t[j]*z[k] for c, i, j, k in terms) % P
        return add(3, evaluate)

    generators = defaultdict(list)
    sectors = defaultdict(list)
    lifts_dim = {}
    lifted = {}
    for w in range(3, order+1, 2):
        f = monomial(w)
        generators[w, 1].append(f)
        if w <= order-3:
            b, c, lifts_dim[w] = lifts(w)
            lifted[w] = [None, f, polynomial_2(w, b), polynomial_3(w, c)]
    for w in range(12, order+1, 2):
        for rel in quadratic_kernel(w):
            pairs = [(a, bracket(lifted[u][r], lifted[v][4-r]))
                      for u, v, a in rel for r in (1, 2, 3)]
            generators[w, 4].append(linear(4, pairs))

    # Independent check against the original weight-12 word-by-word cut.
    from verify_ring_edge_depth_finite import delta
    delta_readings = delta()
    require(len(generators[12, 4]) == 1, "weight 12")
    f = functions[generators[12, 4][0]]
    for y in ((0, 1, 5, -2, 7), (0, 2, 3, 4, 5), (1, 3, 2, 0, 8)):
        target = 0
        for word, coef in enumerate(delta_readings):
            if word.bit_count() == 4 and coef:
                gaps = format(word,"012b").split("1")
                val = coef
                for a, gap in zip(y, gaps):
                    val *= a**len(gap)
                target += val
        require((288*f(y)+target) % P == 0, ("weight-12 cut", y))

    rng = Random(7391)
    points = [tuple(rng.randrange(P) for _ in range(order//3+1))
              for _ in range(2*dimensions(order)[order]+10)]
    def independent(d, candidates):
        if not candidates:
            return []
        length = len(candidates)+2
        require(len(points) >= length, ("points", length))
        pts = [y[:d+1] for y in points[:length]]
        pivots = {}
        keep = []
        for a in candidates:
            row = [functions[a](y) for y in pts]
            for j, t in enumerate(row):
                if t:
                    if j not in pivots:
                        inv = pow(t, -1, P)
                        pivots[j] = [q*inv % P for q in row]
                        keep.append(a)
                        break
                    row[j:] = [(q-t*b)%P for q, b in zip(row[j:], pivots[j][j:])]
        return keep

    dims = dimensions(order)
    for w in range(3, order+1):
        table = {}
        for d in range(1 if w%2 else 2, w//3+1, 2):
            candidates = list(generators.get((w, d), ()))
            for (u, h), vals in generators.items():
                if w-u >= 3 and d-h >= 1:
                    candidates.extend(bracket(i, j) for i in vals for j in sectors[w-u, d-h]
                                      if i != j and (i<j or j not in generators.get((w-u, d-h), ())))
            sectors[w, d] = independent(d, candidates)
            table[d] = len(sectors[w, d])
        print(w, dims[w], table, flush=True)
        if w > order-3:
            for d in table:
                for k in sectors[w, d]:
                    functions[k].cache_clear()
        require(sum(table.values()) == dims[w], ("full rank", w))
        if w in lifts_dim:
            require(table.get(3, 0) == lifts_dim[w], ("lifts", w))
    print("PASS through weight", order)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--weight", type=int, default=33)
    ap.add_argument("--prime", type=int, default=P)
    opts = ap.parse_args()
    n, P = opts.weight, opts.prime
    require(n>=12, "minimum weight 12")
    require(P >= 5 and all(P%i for i in range(2, isqrt(P)+1)), "prime")
    basis(n)
