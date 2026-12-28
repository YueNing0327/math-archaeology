"""Polynomial-size finite depth cut evaluation for the fixed Airy series.

See ring-slope-more.md. Use python -B verify_ring_slope_more.py --depth 12.
No floating point, no tables of large multiple zeta values, no third-party code.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb, isqrt

from verify_ring_edge_depth_finite import (
    EXPECTED, delta, extend, lifted, readings, require, small_bracket, span,
)

# Coordinates: p, V and three additive source variables, of indicated degrees.
DEG3 = (3, 3, -3, 3, 4)
P, V = 0, 1


def polynomials(n, table):
    """P(x), Q(x) for all binary cuts. At weight 3 include 3x gauge."""
    left, right = [Counter() for _ in range(n)], [Counter() for _ in range(n)]
    for i, c in enumerate(table):
        if not c:
            continue
        word = f"{i:0{n}b}"
        blocks = word.split("1")
        require(len(blocks) > 1, "pure zero")
        left[len(blocks[0])][tuple(len(x)+1 for x in blocks[1:])] += c
        right[len(blocks[-1])][tuple(len(x)+1 for x in blocks[:-1])] += c
    if n == 3:
        for side in (left, right):
            side[0][(1, 1, 1)] += 1
    return left, right


def check_universal(n, left, right):
    """Exact checks in the free associative algebra, before any reduction."""
    for side in (left, right):
        for k, row in enumerate(side):
            # The translation derivative U_j -> -(j-1) U_{j-1}.
            diff = Counter()
            for word, c in row.items():
                for i, a in enumerate(word):
                    if a > 1:
                        diff[word[:i]+(a-1,)+word[i+1:]] -= c*(a-1)
            if k+1 < n:
                for word, c in side[k+1].items():
                    diff[word] -= c*(k+1)
            require(not any(diff.values()), ("translation", n, k))
    for k in range(n):
        # Vanishing nonnegative powers in H P - Q H.
        diff = Counter()
        for j in range(n-k):
            extra = (j,) if j else ()
            for word, c in left[k+j].items():
                diff[extra+word] += c
            for word, c in right[k+j].items():
                diff[word+extra] -= c
        require(not any(diff.values()), ("polynomial part", n, k))
    # Reversal, then primitivity of P_0; Q_0 follows by reversal.
    for k in range(n):
        require({w[::-1]: (-1)**(n+1)*c for w, c in left[k].items()} == right[k],
                ("reversal", n, k))
    diff = Counter()
    for word, c in left[0].items():
        for u in product(*(range(j+1) for j in word)):
            a = tuple(i for i in u if i)
            b = tuple(j-i for i, j in zip(u, word) if j != i)
            if a and b:
                diff[a, b] += c
    require(not any(diff.values()), ("primitive", n))
    print("PASS: universal translation, regularity and coproduct at weight", n)


def empty(width):
    return [[0]*width for _ in DEG3]


class Flow:
    def __init__(self, depth, prime, seed_weight=12):
        self.prime = p = prime
        self.length = length = depth-(4 if seed_weight == 12 else 2)
        self.n = n = seed_weight+3*length
        require(p > 2*n+10 and all(p % j for j in range(2, isqrt(p)+1)),
                "modulus must be prime and exceed twice the weight plus ten")
        self.inv = [0]+[pow(i, -1, p) for i in range(1, 2*n+10)]
        self.degrees = [a*self.inv[3] % p for a in DEG3]
        self.H = [empty(n-3*t+1) for t in range(length+1)]
        h = [comb(2*i, i)*pow(4, -i, p) % p for i in range(n+2)]
        self.H[0][V][0] = 1
        for i in range(1, n+1):
            row = (-i*h[i+1], (2*i+1)*h[i], -h[i-1]*pow(i*(2*i-3), -1, p),
                   (i-1)*h[i+1]*self.inv[2], i-1)
            for coord, value in enumerate(row):
                self.H[0][coord][i] = value % p
        self.first = [c[1] for c in self.H[0]]
        self.first_inv = pow(self.first[P], -1, p)
        self.log = lru_cache(None)(self._log)
        self.coeff = lru_cache(None)(self._coeff)
        self.matrix = lru_cache(None)(self._matrix)
        self.small_p, self.small_q = [], []
        for t in range(length+1):
            row = self.H[t]
            if t:
                require(not any(c[1] for c in row), ("stationary U_1", t))
            a, b = self.small(3*t, [c[2] for c in row], [c[3] for c in row])
            self.small_p.append(a)
            self.small_q.append(b)
            if t < length:
                for j in range(1, n-3*(t+1)+1):
                    v = self.variation(self.small_p, self.small_q, 3, t, j)
                    for coord, value in enumerate(v):
                        self.H[t+1][coord][j] = value*self.inv[t+1] % p

    def small(self, w, second, third):
        """At w=0 form the two normalized weight-3 fields; else differentiate."""
        p = self.prime
        plus, minus = empty(3), empty(3)
        for i, d in enumerate(self.degrees):
            u, b = self.first[i], self.first[V]
            x = u*(d+1)*second[V]
            y = second[i]*(d+w+2)*b
            z = third[i]
            lin = -2*second[i]
            if not w:
                x += u*(d+1)*d*b*b*self.inv[2]
                y -= u*self.first[P]
                z += u*(d+1)*(d+2)*b*b*self.inv[3]
                lin += u*(d+1)*b
                plus[i][2] = minus[i][2] = u
            plus[i][0] = (z-2*x+y) % p
            minus[i][0] = (z-2*y+x) % p
            plus[i][1] = minus[i][1] = lin % p
        return plus, minus

    def base(self, kind, k, t):
        if kind == 0:   # 1+sA
            return self.H[t][P][k-1]
        if kind == 1:   # B
            return self.H[t][V][k]
        # A/(a_1 s)
        return self.H[t][P][k+1]*self.first_inv % self.prime

    def _log(self, kind, k, t):
        """[s^k u^t] s d/ds log(base)."""
        result = k*self.base(kind, k, t)
        for j in range(1, k):
            for h in range(t+1):
                result -= self.base(kind, j, h)*self.log(kind, k-j, t-h)
        return result % self.prime

    def _coeff(self, kind, a, b3, k, t):
        """[s^k u^t] base(kind)^a B^(b3/3)."""
        if not k:
            return int(not t)
        b = b3*self.inv[3] % self.prime
        result = 0
        for j in range(1, k+1):
            for r in range(t if j == k else 0, t+1):
                z = b*self.log(1, j, r)
                if a:
                    z += a*self.log(kind, j, r)
                result += z*self.coeff(kind, a, b3, k-j, t-r)
        return result*self.inv[k] % self.prime

    def variation(self, left, right, w, t, j):
        """[s^j u^t] of H P-Q H on coordinates at p=0,V=1."""
        result = [0]*len(DEG3)
        for h in range(t+1):
            a, b = left[h], right[h]
            H = self.H[t-h]
            # The identity p term contributes only to nonnegative x powers.
            for i, d in enumerate(DEG3):
                for k, value in enumerate(a[i]):
                    if value:
                        result[i] += value*self.coeff(0, k, 3*(w+3*h-k)+d, j+k, t-h)
                for k, value in enumerate(b[V]):
                    if value:
                        result[i] -= value*(self.degrees[i]+3*(t-h)+j+k)*H[i][j+k]
                for k, value in enumerate(b[P]):
                    if value and j+k > 1:
                        result[i] += value*(j+k-1)*H[i][j+k-1]
        return [a % self.prime for a in result]

    def _matrix(self, k, l, b3, h):
        """One U_k, coefficient u^h on p^l V^(b3/3)."""
        result = [0]*(l+k)
        for r in range(min(l, k)+1):
            factor = comb(l, r)*pow(self.first[P], r, self.prime)
            for i in range(max(1, r), k+1):
                # Coefficient of A^r B^(b3/3) at i.
                v = self.coeff(2, r, b3, i-r, h)
                result[l-r+k-i] += factor*v*comb(k-1, i-1)*(-1)**(k-i)
        return [x % self.prime for x in result]

    def source(self, k):
        return [[[(-1)**l*comb(k-1, l)*v[k-l] % self.prime for l in range(k)]
                 for v in row] for row in self.H]

    def apply(self, k, table):
        if table is None:
            return self.source(k)
        r = len(table[0][0])
        result = [empty(r+k) for _ in self.H]
        for t, row in enumerate(table):
            for i, poly in enumerate(row):
                for l, value in enumerate(poly):
                    if not value:
                        continue
                    b3 = 3*(r+3*t-l)+DEG3[i]
                    for h in range(self.length+1-t):
                        target = result[t+h][i]
                        for a, c in enumerate(self.matrix(k, l, b3, h)):
                            target[a] += value*c
        for row in result:
            for poly in row:
                for j, value in enumerate(poly):
                    poly[j] = value % self.prime
        return result

    def add(self, result, term, scale=1):
        for out, inp in zip(result, term):
            for target, source in zip(out, inp):
                for a, c in enumerate(source):
                    target[a] = (target[a]+scale*c) % self.prime

    def seed(self, cuts):
        """Apply the fixed polynomial of weight 8, 10 or 12 by a midpoint split."""
        width_seed = len(cuts[0])
        @lru_cache(None)
        def suffix(word):
            return self.apply(word[0], suffix(word[1:])) if word else None

        result = []
        for cut in cuts:
            terms = {}
            for word, scale in cut[0].items():
                k = 0
                for idx, z in enumerate(word):
                    k += z
                    if k >= width_seed//2:
                        terms.setdefault((word[:idx], z), []).append((word[idx+1:], scale))
                        break
            bundles = {}
            for (prefix, bridge), tails in terms.items():
                if tails[0][0]:
                    r = sum(tails[0][0])
                    bundle = [empty(r) for _ in self.H]
                    for tail, scale in tails:
                        self.add(bundle, suffix(tail), scale)
                    block = self.apply(bridge, bundle)
                    scale = 1
                else:
                    require(len(tails) == 1, "empty suffix")
                    block = self.source(bridge)
                    scale = tails[0][1]
                width = width_seed-sum(prefix)
                if prefix not in bundles:
                    bundles[prefix] = [empty(width) for _ in self.H]
                self.add(bundles[prefix], block, scale)
            acc = [empty(width_seed) for _ in self.H]
            for prefix, block in bundles.items():
                for k in reversed(prefix):
                    block = self.apply(k, block)
                self.add(acc, block)
            result.append(acc)
        suffix.cache_clear()
        return tuple(result)

    def act(self, result, one, two, weight_two, sign):
        """Vector field one acts on the coefficient functions of two."""
        for i, row in enumerate(two):
            output = result[i]
            for l, x in enumerate(row):
                if not x:
                    continue
                factor = (weight_two+self.degrees[i]-l) % self.prime
                for j, y in enumerate(one[V]):
                    output[l+j] += sign*x*y*factor
                if l:
                    for j, y in enumerate(one[P]):
                        output[l+j-1] += sign*x*y*l

    def step(self, left, right, w):
        next_left, next_right = [], []
        for t in range(len(left)-1):
            first, d2, d3 = (self.variation(left, right, w, t, j) for j in (1, 2, 3))
            require(not any(first), ("stationary variation of U_1", w, t))
            dp, dq = self.small(w+3*t, d2, d3)
            for series, small, deriv, new in (
                    (left, self.small_p, dp, next_left),
                    (right, self.small_q, dq, next_right)):
                result = empty(w+3)
                for i, poly in enumerate(series[t+1]):
                    for j, v in enumerate(poly):
                        result[i][j] += (t+1)*v
                    for j, v in enumerate(deriv[i]):
                        result[i][j] -= v
                for h in range(t+1):
                    self.act(result, small[t-h], series[h], w+3*h, 1)
                    self.act(result, series[h], small[t-h], 3+3*(t-h), -1)
                new.append([[v % self.prime for v in poly] for poly in result])
        return next_left, next_right

    def read(self, left, n):
        p = self.prime
        z = 2*self.inv[3] % p
        c, f, g = [sum(x*pow(-self.inv[2], i, p) for i, x in enumerate(poly))
                   *pow(288, -1, p) % p for poly in left[0][2:]]
        a = (-2*pow(z, n, p)*f+pow(z, n-1, p)*c*self.inv[2]) % p
        b = (pow(z, n, p)*g-4*self.inv[3]*pow(z, n-1, p)*c) % p
        return c, a, b


def companion(seed):
    """Weight 8 or 10, normalized as 288*[partial_(seed-3),partial_3]."""
    r = seed-3
    scale = {5: 18, 7: 16}[r]
    values = [(288//scale)*c for c in small_bracket(r, 3)]
    for i, c in enumerate(values):
        word = tuple(map(int, format(i, f"0{seed}b")))
        require(i.bit_count() >= 2 or not c, ("depth below two", seed, i))
        expected = span.compose(word, (r, 3))-span.compose(word, (3, r))
        require(c == 288*expected, ("direct cuts", seed, i))
    table = polynomials(seed, values)
    direct = {}
    for w in range(seed, seed+7, 3):
        if w > seed:
            values = extend(values, w-3)
        direct[w] = readings(w, values)
        require(all(direct[w]), ("direct values", w))
        print("Direct check, weight", w, *map(str, direct[w]))
    return table, direct


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=12)
    parser.add_argument("--prime", type=int, default=1000000007)
    parser.add_argument("--seed", type=int, choices=(8, 10, 12), default=12,
                        help="initial cut weight; --depth is the last tested depth")
    args = parser.parse_args()
    seed = args.seed
    start = 4 if seed == 12 else 2
    require(args.depth >= start, "threshold")
    if seed == 12:
        table, direct = polynomials(12, delta()), EXPECTED
    else:
        table, direct = companion(seed)
    check_universal(3, *polynomials(3, [3*t for t in lifted(3)]))
    # Companion detector T_m starts with [partial_5,partial_3].
    five = polynomials(5, [5*t for t in lifted(5)])
    for side in five:
        side[0][(1,)*5] += 18  # (18*5) times the regularization U_1^5/5
    check_universal(5, *five)
    if seed == 10:
        seven = polynomials(7, [7*t for t in lifted(7)])
        for side in seven:
            side[0][(1,)*7] += 16
        check_universal(7, *seven)
    check_universal(seed, *table)
    p = args.prime
    flow = Flow(args.depth, p, seed)
    left, right = flow.seed(table)
    print("Residues at the prime", p, "(C, a, b)")
    for d in range(start, args.depth+1):
        n = seed+3*(d-start)
        if d > start:
            left, right = flow.step(left, right, n-3)
        for series in (left, right):
            for t, row in enumerate(series):
                require(not any(any(poly[n-d+1:]) for poly in row),
                        ("degree bound from depth", d, t))
        values = flow.read(left, n)
        print(d, *values, flush=True)
        if n in direct:
            expected = tuple(x.numerator*pow(x.denominator, -1, p) % p
                             for x in direct[n])
            require(values == expected, ("independent cross-check", n, values, expected))
        require(all(values), ("vanishing residue, try another prime", n, values))
    print("PASS: finite nonzero cut certificates, not a period injectivity test.")


if __name__ == "__main__":
    main()
