"""Full weight-51 certificate. See ring-edge-51.md.
Python 3.10+, NumPy and python-flint. Never rely on a sampled rank upper bound.
"""
import argparse
from collections import defaultdict
from functools import cache
from itertools import combinations
from math import comb, isqrt
from random import Random

import flint
import numpy as np

import verify_ring_slope_upper as exact
import verify_ring_slope_more as air
from verify_ring_edge_completion import sample_plan, witness
from verify_ring_diagonal_grid import common_data

require = exact.require


def edge_dimensions():
    """Proved subalgebra dimensions, not predicted full dimensions."""
    words = [1]
    trace = [4]
    lie = [0]
    for d in range(1, 18):
        words.append(words[d-1] + (words[d-4] if d >= 4 else 0))
        trace.append(trace[d-1]+trace[d-4] if d >= 4 else 1)
        numerator = trace[d] - sum(i*lie[i] for i in range(1, d) if d % i == 0)
        require(numerator % d == 0, "Lie dimension")
        lie.append(numerator//d)
    square = [sum(words[i]*words[n-i] for i in range(n+1)) for n in range(16)]
    triple = sum(words[i]*square[12-i] for i in range(13)) - words[4]
    require(triple % 3 == 0, "third offset")
    third = words[14]+words[11]-words[13]+square[13]+square[10]+triple//3
    return {15: third, 17: lie[17]}


def certify(prime, seed, data, edge_only=False, fourth=False):
    # Optional fourth band through d=15: no claim about the full weight 53.
    limit = 53 if fourth else 51
    edge_only = edge_only or fourth
    max_offset = 4 if fourth else 3
    max_marker = 12+2*max_offset if edge_only else 48
    omit = () if fourth else (47, 49, 50)
    edges = edge_dimensions()
    require(edges == {15: 780, 17: 14}, edges)
    require(1000000 <= prime <= 1000033 and all(prime % j for j in range(2, isqrt(prime)+1)), "prime")
    grid = (20 if fourth else 19) if edge_only else 18
    target = sample_plan(limit)
    exact.P = prime
    rng = Random(seed)
    values = rng.sample(range(prime), grid)
    data_lift, word_table = data

    @cache
    def points(d):
        base = list(combinations(range(grid), d+1))
        # Swap one adjacent pair at a time. A new subsequence must contain
        # both labels of the reversed pair. The original order is a prefix.
        if not edge_only and d <= 13:
            for i in (0, 2):
                order = list(range(grid))
                order[i], order[i+1] = order[i+1], order[i]
                base.extend(q for q in combinations(order, d+1) if i in q and i+1 in q)
        return base

    @cache
    def power_table(d):
        coords = np.array([[values[j] for j in pt] for pt in points(d)], dtype=np.int64).T
        x = (coords[1:]-coords[0]) % prime
        table = [np.ones_like(x)]
        for _ in range(limit):
            table.append(table[-1]*x % prime)
        return table

    @cache
    def maps(r, s):
        # Generate the three index vectors once per ordered depth split.
        ids_left = {pt: j for j, pt in enumerate(points(r))}
        ids_right = {pt: j for j, pt in enumerate(points(s))}
        result = []
        for i in range(s+1):
            left, main, sub = [], [], []
            for p in points(r+s):
                left.append(ids_left[p[i:i+r+1]])
                main.append(ids_right[p[:i+1]+p[i+r+1:]])
                if i:
                    sub.append(ids_right[p[:i]+p[i+r:]])
            result.append(tuple(np.array(v, dtype=np.intp) for v in (left, main, sub)))
        return result

    def action(x, y, panel):
        r, f = x
        s, g = y
        if panel is None:
            addresses = maps(r, s)
            n = len(points(r+s))
        else:
            idx, subsets = panel
            n = len(idx) if not isinstance(idx, slice) else idx.stop
            if (r, s) not in subsets:
                subsets[r, s] = [tuple(v[idx] if v.size else v for v in triple)
                                 for triple in maps(r, s)]
            addresses = subsets[r, s]
        out = np.zeros(n, dtype=np.int64)
        for i, (a, b, c) in enumerate(addresses):
            out += np.multiply(f[a], g[b]-g[c] if i else g[b], dtype=np.int64)
        return out

    def bracket(x, y, panel=None):
        return (x[0]+y[0], (action(x, y, panel)-action(y, x, panel)) % prime)

    def lifted(m, d, coef):
        table = power_table(d)
        out = np.zeros(len(points(d)), dtype=np.int64)
        if d == 2:
            for i, c in enumerate(coef):
                out += exact.reduction(c)*(table[i][0]*table[m-i][1] % prime)
        else:
            for (i, j), c in coef.items():
                if c:
                    term = table[i][0]*table[j][1] % prime
                    out += exact.reduction(c)*(term*table[m-i-j][2] % prime)
        return (d, out % prime)

    def keep_basis(w, d, candidates, pairs, final):
        expected = target[w, d]
        size = len(candidates)+len(pairs)
        if not size:
            require(expected == 0, ("empty", w, d))
            return []
        # Offset (w-3d)/2 is additive and nonnegative, so only offsets
        # <= 6 must be retained on the larger grid to reach the last cells.
        total = len(points(d)) if w-3*d <= 12 else comb(grid, d+1)
        count = expected
        require(0 < expected <= min(total, size), ("plan", w, d))
        idx = np.array(rng.sample(range(total), count), dtype=np.intp)
        matrix = np.empty((count, size), dtype=np.int64)
        for i, (_, vals) in enumerate(candidates):
            matrix[:, i] = vals[idx]
        panel = (idx if final else slice(total)), {}
        for i, (x, y) in enumerate(pairs, start=len(candidates)):
            degree, vals = bracket(x, y, panel)
            if final:
                matrix[:, i] = vals
            else:
                matrix[:, i] = vals[idx]
                candidates.append((degree, vals.astype(np.int32)))
        if count <= 256:
            red, rank = flint.nmod_mat(matrix.tolist(), prime).rref(inplace=True)
            require(rank == expected, ("rank", w, d, rank, expected))
            selected = []
            j = 0
            for i in range(rank):
                while not red[i, j]:
                    j += 1
                selected.append(j)
                j += 1
        else:
            selected = witness(matrix, prime)
        return range(count) if final else [candidates[j] for j in selected]

    generators = defaultdict(list)
    sectors = {}
    layers = {}
    for w in range(3, limit+1, 2):
        x = (1, power_table(1)[w-1][0])
        generators[w, 1].append(x)
        if w in data_lift:
            b, c, _ = data_lift[w]
            layers[w] = (None, x, lifted(w-2, 2, b), lifted(w-3, 3, c))
    for w in range(12, max_marker+1, 2):
        for rel in exact.quadratic_kernel(w):
            row = np.zeros(len(points(4)), dtype=np.int64)
            for u, v, coef in rel:
                for r in (1, 2, 3):
                    row += coef*bracket(layers[u][r], layers[v][4-r])[1]
            generators[w, 4].append((4, row % prime))

    require(len(generators[12, 4]) == 1, "weight 12")
    for j in rng.sample(range(len(points(4))), 5):
        coords = [values[i] for i in points(4)[j]]
        expected = 0
        for mask, coeff in enumerate(word_table):
            if mask.bit_count() == 4 and coeff:
                val = coeff
                for a, gap in zip(coords, format(mask, "012b").split("1")):
                    val *= a**len(gap)
                expected += val
        require((int(generators[12, 4][0][1][j])*288+expected) % prime == 0, "binary overlap")

    dims = exact.dimensions(limit)
    result = {}
    for w in range(3, limit+1):
        if w in omit:
            continue
        # Free all cells which cannot be the right factor of another required bracket.
        remaining = [v for v in range(w, limit+1) if v not in omit]
        for key in list(sectors):
            if not any((v-key[0], r) in generators for v in remaining for r in (1, 4)):
                del sectors[key]
        report = {}
        for d in range(2-w % 2, w//3+1, 2):
            if edge_only and w-3*d > 2*max_offset:
                continue
            if not edge_only and w == limit and d in edges:
                report[d] = edges[d]
                print("theorem", w, d, "dimension lower bound", edges[d], flush=True)
                continue
            candidates = list(generators.get((w, d), ()))
            pairs = []
            for (m, r), factors in generators.items():
                right = sectors.get((w-m, d-r))
                if not right:
                    continue
                for x in factors:
                    for y in right:
                        if (x is not y and not (m > w-m and
                                any(y is z for z in generators.get((w-m, d-r), ())))):
                            pairs.append((x, y))
            reduced = keep_basis(w, d, candidates, pairs, w == limit)
            if w >= 45:
                print("block", w, d, "rank", len(reduced), flush=True)
            if w+3 <= limit:
                sectors[w, d] = reduced
            report[d] = len(reduced)
            del reduced, candidates
        total = sum(report.values())
        if not edge_only:
            print(f"mod {prime}, weight {w}: {total}/{dims[w]} {report}", flush=True)
            require(total == dims[w], ("not full", w, total, dims[w]))
        if w in data_lift and w >= 5 and (not edge_only or w <= 9+2*max_offset):
            require(report.get(3, 0) == data_lift[w][2], ("triple span", w))
        result[w] = report
    if fourth:
        from verify_ring_edge_series import series
        upper = series("upper", 15, 4)
        values = [result[3*d+8][d] for d in range(1, 16)]
        require(values == [upper[d][4] for d in range(1, 16)], ("fourth", values))
        print("fourth band", values, flush=True)
    elif edge_only:
        require(result[limit] == edges, ("edge rank", result[limit]))
    print("PASS:", "edge minors" if edge_only else "full weight",
          limit, "mod", prime, "grid", grid, "seed", seed, flush=True)
    return result


def fields(flow, seed, end):
    result = {4: seed}
    for d in range(4, end):
        result[d+1] = flow.step(*result[d], 3*d)
    return result


class Tangent(air.Flow):
    """Store a single first-order direction of degree 3i in time slot i."""
    def __init__(self, base, history, i, sign=1):
        self.ref_flow, self.history, self.shift = base, history, i
        self.sign = sign
        super().__init__(min(2*i, base.length)+4, base.prime)

    def variation(self, left, right, w, t, j):
        val = super().variation(left, right, w, t, j)
        if w != 3 or t+1 < self.shift:
            return val
        # Insert the initial variation at slot i, then integrate the variation
        # by dividing by t+1-i rather than t+1. The raw part is unchanged.
        if t+1 == self.shift:
            delta = self.ref_flow.variation(*self.history[self.shift], 3*self.shift, 0, j)
            return [(c+self.sign*(t+1)*v) % self.prime for c, v in zip(val, delta)]
        ref = self.ref_flow.H[t+1]
        return [(c+self.shift*(c-(t+1)*a[j])*self.inv[t+1-self.shift]) % self.prime
                for c, a in zip(val, ref)]

    def step(self, left, right, w):
        # Here we differentiate instead of integrating. Only the shifted
        # perturbation needs the correction (t+1-i) - (t+1).
        updated = super().step(left, right, w)
        for old, ref, new in zip((left, right), self.history[w//3], updated):
            for t in range(self.shift-1, len(new)):
                for dst, src, original in zip(new[t], old[t+1], ref[t+1]):
                    for k, (a, b) in enumerate(zip(src, original)):
                        dst[k] = (dst[k]-self.shift*(a-b)) % self.prime
        return updated


def directional_fields(base, history, table, i):
    """Linearize along 288*D_i, or along the unscaled small flow when i=1."""
    plus = Tangent(base, history, i, 1)
    seed = plus.seed(table)
    # All operations before the first time derivative are triangular in t.
    # Only the very last seed slot 2*i can contain a quadratic term.
    if plus.length == 2*i:
        minus = Tangent(base, history, i, -1).seed(table)
        for pos, neg, ref in zip(seed, minus, history[4]):
            for t, (row, opposite, orig) in enumerate(zip(pos, neg, ref)):
                for new, reverse, initial in zip(row, opposite, orig):
                    for k, (u, v, c) in enumerate(zip(new, reverse, initial)):
                        if t < 2*i:
                            require((u+v-2*c) % base.prime == 0, ("linearity", i, t))
                        else:
                            new[k] = (c+(u-v)*base.inv[2]) % base.prime

    result = {}
    for d, sides in fields(plus, seed, plus.length+4-i).items():
        for side, series in enumerate(sides):
            ref = history[d][side]
            require(series[:i] == ref[:i], ("lower slots", i, d))
            for t, row in enumerate(series[i:]):
                diff = [[(a-b) % base.prime for a, b in zip(x, y)]
                        for x, y in zip(row, ref[i+t])]
                if i == 1:
                    # Perturbing the initial point along the small flow is
                    # exactly time differentiation, not a second algorithm.
                    expected = [[v*(t+1) % base.prime for v in x] for x in ref[t+1]]
                    require(diff == expected, ("time derivative", d, t))
                else:
                    result[i, d, t, side] = diff
    return result


def airy(prime):
    """Full minors for C, a, b on the diagonal 4 <= depth <= 17."""
    table = air.polynomials(12, air.delta())
    air.check_universal(12, *table)
    air.check_universal(3, *air.polynomials(3, [3*c for c in air.lifted(3)]))
    base = air.Flow(17, prime)
    history = fields(base, base.seed(table), 17)
    history[1] = base.small_p, base.small_q
    tangent = {}
    for i in (1, *range(4, 11)):
        tangent.update(directional_fields(base, history, table, i))
    unit = pow(288, -1, prime)

    def bracket(i, j, steps=0):
        require(steps in (0, 1), "first jet only")
        result = []
        for side in (0, 1):
            series = []
            for t in range(steps+1):
                row = air.empty(3*(i+j))
                for h in range(t+1):
                    base.act(row, history[j][side][h], history[i][side][t-h], 3*(i+t-h), 1)
                    base.act(row, history[i][side][h], history[j][side][t-h], 3*(j+t-h), -1)
                    # Moving the initial direction to the current point adds
                    # the next direction at order one (h=1).
                    for dst, pos, neg in zip(row, tangent[j+h, i, t-h, side],
                                             tangent[i+h, j, t-h, side]):
                        for k, v in enumerate(pos):
                            dst[k] += v
                        for k, v in enumerate(neg):
                            dst[k] -= v
                # Both inputs carry 288. Preserve one copy for Flow.read.
                for dst in row:
                    for k, value in enumerate(dst):
                        dst[k] = value*unit % prime
                    require(not any(dst[2*(i+j):]), ("depth", i, j))
                series.append(row)
            result.append(series)
        return tuple(result)

    for d in range(4, 18):
        rows = [base.read(history[d][0], 3*d)]
        if 3*d in air.EXPECTED:
            expected = tuple(x.numerator*pow(x.denominator, -1, prime) % prime
                             for x in air.EXPECTED[3*d])
            require(rows[0] == expected, ("direct cut", d))
        if d >= 9:
            i = (d-1)//2
            first = bracket(i, d-i)
            rows.append(base.read(first[0], 3*d))
        if d >= 11:
            j = d-i
            second = bracket(i-1, j+1)
            rows.append(base.read(second[0], 3*d))
            previous = bracket(i-1, j, 1)
            advanced = base.step(*previous, 3*(d-1))
            for side in (0, 1):
                for dst, x, y in zip(advanced[side][0], first[side][0], second[side][0]):
                    require(all((a-b-c) % prime == 0 for a, b, c in zip(dst, x, y)),
                            ("Jacobi", d, side))
        minors = []
        for cols in combinations(range(3), len(rows)):
            matrix = [[row[k] for k in cols] for row in rows]
            minors.append(int(flint.nmod_mat(matrix, prime).det()))
        require(all(minors), ("minor", d, minors))
        print("mod", prime, "depth", d, "rows", rows, "minors", minors, flush=True)
    print("PASS: Airy diagonal at", prime, flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--primes", type=int, nargs="+")
    parser.add_argument("--seed", type=int, default=51051)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--edge-only", action="store_true",
                       help="direct minors for the two theorem cells on a separate grid")
    modes.add_argument("--fourth", action="store_true",
                       help="fourth offset through depth 15, not the full weight 53")
    modes.add_argument("--airy", action="store_true",
                       help="diagonal Airy minors for 4 <= depth <= 17")
    opts = parser.parse_args()
    if opts.airy:
        for prime in opts.primes or (1000000007, 1000000009):
            airy(prime)
        return
    data = common_data(20 if opts.fourth else 18 if opts.edge_only else 48)
    previous = None
    for i, prime in enumerate(opts.primes or (1000003,)):
        got = certify(prime, opts.seed+i, data, opts.edge_only, opts.fourth)
        require(previous is None or got == previous, "prime mismatch")
        previous = got


if __name__ == "__main__":
    main()
