"""Fourth-offset rank certificates on bounded-multiplicity grids.

This tests only the subalgebra, not full weights.  The labels in a row
occur in order, each with multiplicity 0 through its prescribed cap.
Deleting coordinates preserves the grid; coherent rows, including repeated
points, can therefore be reused recursively.  See ring-edge-four.md.
"""
import argparse
from collections import defaultdict
from functools import cache
from math import isqrt
from random import Random

import numpy as np

import verify_ring_slope_upper as exact
from verify_ring_diagonal_grid import common_data
from verify_ring_edge_completion import witness
from verify_ring_edge_series import series

require = exact.require


@cache
def rows(caps, count):
    """Increasing label strings with repetitions, grouped by last count."""
    if not count:
        return [()]
    if not caps or sum(caps) < count:
        return []
    last = len(caps)-1
    return [base + (last,)*k for k in range(min(caps[-1], count)+1)
            for base in rows(caps[:-1], count-k)]


class Grid:
    def __init__(self, caps, prime, seed):
        self.caps = caps
        self.prime = prime
        self.random = Random(seed)
        self.labels = self.random.sample(range(prime), len(caps))
        self.addresses = {}

    def points(self, depth):
        return rows(self.caps, depth+1)

    def maps(self, r, s):
        if (r, s) in self.addresses:
            return self.addresses[r, s]
        left = {pt: j for j, pt in enumerate(self.points(r))}
        right = {pt: j for j, pt in enumerate(self.points(s))}
        # Use cyclic insertion. Sorting each cyclic interval just rotates
        # it, including when its first and last labels happen to agree.
        addresses = []
        n = r+s+1
        for i in range(n):
            stop = i+r+1
            indices = np.empty((3, len(self.points(r+s))), dtype=np.int32)
            for j, p in enumerate(self.points(r+s)):
                if stop <= n:
                    a, b, c = p[i:stop], p[:i+1]+p[stop:], p[:i]+p[stop-1:]
                else:
                    k = stop-n
                    a, b, c = p[:k]+p[i:], p[k:i+1], p[k-1:i]
                indices[0, j] = left[a]
                indices[1, j] = right[b]
                indices[2, j] = right[c]
            addresses.append(indices)
        self.addresses[r, s] = addresses
        return addresses

    def bracket(self, left, right):
        r, x = left
        s, y = right
        out = np.zeros(len(self.points(r+s)), dtype=np.int64)
        for a, b, c in self.maps(r, s):
            out += np.multiply(x[a], y[b]-y[c], dtype=np.int64)
        return r+s, (out % self.prime).astype(np.int32)

    def ordinary_bracket(self, left, right, indices=None):
        """Independent check using the noncyclic action and direct indexing."""
        def action(first, second):
            r, x = first
            s, y = second
            xx = dict(zip(self.points(r), map(int, x)))
            yy = dict(zip(self.points(s), map(int, y)))
            values = []
            points = self.points(r+s)
            selected = points if indices is None else (points[i] for i in indices)
            for p in selected:
                total = 0
                for i in range(s+1):
                    val = yy[p[:i+1]+p[i+r+1:]]
                    if i:
                        val -= yy[p[:i]+p[i+r:]]
                    total += xx[p[i:i+r+1]]*val
                values.append(total)
            return np.array(values, dtype=np.int64)
        return (action(left, right)-action(right, left)) % self.prime

    def generators(self, data):
        # Only the first three layers of the inhomogeneous lifts are
        # needed. They must be combined using the noncyclic formula.
        lifts, delta = data
        generators = {}
        powers = {}
        for depth in (1, 2, 3):
            coords = np.array([[self.labels[i] for i in pt] for pt in self.points(depth)],
                              dtype=np.int64).T
            x = (coords[1:]-coords[0]) % self.prime
            table = [np.ones_like(x)]
            for _ in range(16):
                table.append(table[-1]*x % self.prime)
            powers[depth] = table

        def lift(weight, d, coefficients):
            table = powers[d]
            out = np.zeros(len(self.points(d)), dtype=np.int64)
            index = enumerate(coefficients) if d == 2 else coefficients.items()
            for key, c in index:
                if not c:
                    continue
                indices = (key,) if d == 2 else key
                term = exact.reduction(c)
                for pos, exponent in enumerate((*indices, weight-d-sum(indices))):
                    term = term*table[exponent][pos] % self.prime
                out += term
            return d, out % self.prime

        layers = {}
        for w, (b, c, _) in lifts.items():
            first = 1, powers[1][w-1][0]
            layers[w] = None, first, lift(w, 2, b), lift(w, 3, c)
            if w <= 11:
                generators[1, (w-3)//2] = first
        for w in range(12, 21, 2):
            for rel in exact.quadratic_kernel(w):
                result = np.zeros(len(self.points(4)), dtype=np.int64)
                for u, v, coef in rel:
                    for r in (1, 2, 3):
                        result += coef*self.ordinary_bracket(layers[u][r], layers[v][4-r])
                key = 4, (w-12)//2
                require(key not in generators, ("unexpected extra marker", w))
                generators[key] = 4, result % self.prime
        require(len(generators) == 9, "marker count")
        for j, pt in enumerate(self.points(4)):
            coords = [self.labels[i] for i in pt]
            expected = 0
            for mask, coeff in enumerate(delta):
                if mask.bit_count() == 4 and coeff:
                    val = coeff
                    for a, gap in zip(coords, format(mask, "012b").split("1")):
                        val *= a**len(gap)
                    expected += val
            require((int(generators[4, 0][1][j])*288+expected) % self.prime == 0,
                    ("binary overlap", pt))
        return generators

    def basis(self, generators, previous, d, j, expected, last):
        if expected == 0:
            return []
        direct = [generators[d, j]] if (d, j) in generators else []
        pairs = [(x, y) for (r, a), x in generators.items()
                 for y in previous.get((d-r, j-a), ()) if x is not y]
        n = len(self.points(d))
        size = len(direct)+len(pairs)
        require(expected <= min(n, size), ("plan", d, j, n, expected, size))
        # Use disjoint, randomly weighted groups of actual rows.  A full
        # rank after this linear map implies the same lower bound before it.
        available = self.random.sample(range(n), min(n, 8*expected))
        addresses = np.array(available, dtype=np.int32)
        weights = np.array([self.random.randrange(1, self.prime) for _ in available],
                           dtype=np.int64)
        matrix = np.empty((expected, size), dtype=np.int64, order="F")
        candidates = []
        checked = set()
        for k in range(size):
            if k < len(direct):
                item = direct[k]
            else:
                x, y = pairs[k-len(direct)]
                item = self.bracket(x, y)
                if x[0] not in checked:
                    checked.add(x[0])
                    test = addresses if d <= 5 else addresses[:13]
                    require(np.array_equal(item[1][test], self.ordinary_bracket(x, y, test)),
                            ("cyclic check", d, j, x[0]))
            projection = item[1][addresses]*weights
            sums = projection[:expected].copy()
            for start in range(expected, len(projection), expected):
                tail = projection[start:start+expected]
                sums[:len(tail)] += tail
            matrix[:, k] = sums % self.prime
            if not last:
                candidates.append(item)
        indices = witness(matrix, self.prime)
        require(len(indices) == expected, ("pivots", d, j))
        return range(expected) if last else [candidates[k] for k in indices]

    def certify(self, data, limit):
        exact.P = self.prime
        generators = self.generators(data)
        expected = series("upper", limit, 4)
        previous = {}
        # Fourth-offset Hilbert deficit, including the depth-1 exception
        # separately.  This only labels the displayed quotient sizes.
        deficit = [0, 0, 2, 2, 2, 4, 3, 1, 1]+[0]*limit
        for d in range(1, limit+1):
            deficit[d] += deficit[d-1] + (deficit[d-4] if d >= 4 else 0)
            self.addresses.clear()
            for j in range(5):
                basis = self.basis(generators, previous, d, j, expected[d][j], d == limit)
                if d == 3 and j <= 4:
                    require(len(basis) == data[0][9+2*j][2], ("triple lift", j))
                if d < limit:
                    previous[d, j] = basis
            for j in range(5):
                previous.pop((d-4, j), None)
            print(f"d={d:2d} W={3*d+8:2d} rows={len(self.points(d)):5d} "
                  f"rank={len(basis):4d} quotient={deficit[d]:4d}", flush=True)
        print("PASS: offset four through", limit, "mod", self.prime,
              "caps", self.caps, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, choices=range(5, 19), default=16)
    parser.add_argument("--caps", type=int, nargs="+")
    parser.add_argument("--prime", type=int, choices=(1000003, 1000033), default=1000003)
    parser.add_argument("--seed", type=int, default=56160)
    args = parser.parse_args()
    # The elimination routine checks the row limit and all pivot blocks.
    require(all(args.prime % j for j in range(2, isqrt(args.prime)+1)), "prime")
    small_count = {18: 1, 17: 3}.get(args.depth, 6)
    caps = tuple(args.caps or ([3]*small_count+[4]*(8-small_count)))
    require(min(caps) >= 1, "multiplicity")
    grid = Grid(caps, args.prime, args.seed)
    grid.certify(common_data(20), args.depth)


if __name__ == "__main__":
    main()
