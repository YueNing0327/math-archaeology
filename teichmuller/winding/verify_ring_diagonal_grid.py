"""Shared-grid modular rank certificates. See ring-diagonal-grid.md.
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
from verify_ring_edge_depth_finite import delta

require = exact.require


def common_data(limit):
    lifts = {}
    for w in range(3, limit-2, 2):
        lifts[w] = exact.lifts(w)
        print("exact lift", w, "free:", lifts[w][2], flush=True)
    return lifts, delta()


def certify(limit, grid, prime, seed, data, compact=False):
    require(100 <= prime <= 2000000 and all(prime % j for j in range(2, isqrt(prime)+1)), "prime")
    require(12 <= limit <= 50 and grid >= 8, "limit")
    exact.P = prime
    rng = Random(seed)
    values = rng.sample(range(prime), grid)
    data_lift, word_table = data

    @cache
    def points(d):
        base = list(combinations(range(grid), d+1))
        if limit >= 46 and not compact:
            # Add a second ordering, swapping labels 0 and 1.
            # If a subsequence misses either label, it is already in base.
            base += [(1, 0)+q for q in combinations(range(2, grid), d-1)]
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
            n = len(idx)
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

    def keep_basis(d, candidates, pairs, final):
        size = len(candidates)+len(pairs)
        if not size:
            return []
        count = min(size+6, len(points(d)))
        require(count > 0, ("empty grid", d))
        idx = np.array(rng.sample(range(len(points(d))), count), dtype=np.intp)
        if compact and final:
            # Last three weights cannot serve as inputs. Only evaluate
            # the chosen points; the scalar rank alone is sufficient.
            panel = idx, {}
            data_rows = [p[1][idx].tolist() for p in candidates]
            data_rows.extend(bracket(x, y, panel)[1].tolist() for x, y in pairs)
            return range(flint.nmod_mat(data_rows, prime).rank())
        for x, y in pairs:
            degree, vals = bracket(x, y)
            candidates.append((degree, vals.astype(np.int32) if compact else vals))
        mat = np.stack([p[1][idx] for p in candidates], axis=1)
        rows = mat.tolist()
        red, rank = flint.nmod_mat(rows, prime).rref(inplace=True)
        keep, j = [], 0
        for i in range(rank):
            while j < len(candidates) and not red[i, j]:
                j += 1
            require(j < len(candidates) and red[i, j] == 1, "pivot")
            keep.append(candidates[j])
            j += 1
        return keep

    generators = defaultdict(list)
    sectors = {}
    layers = {}
    for w in range(3, limit+1, 2):
        x = (1, power_table(1)[w-1][0])
        generators[w, 1].append(x)
        if w in data_lift:
            b, c, _ = data_lift[w]
            layers[w] = (None, x, lifted(w-2, 2, b), lifted(w-3, 3, c))
    for w in range(12, limit+1, 2):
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
        report = {}
        for d in range(2-w % 2, w//3+1, 2):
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
            reduced = keep_basis(d, candidates, pairs, w+3 > limit)
            if w+3 <= limit:
                sectors[w, d] = reduced
            report[d] = len(reduced)
            del reduced, candidates
        total = sum(report.values())
        print(f"mod {prime}, weight {w}: {total}/{dims[w]} {report}", flush=True)
        require(total == dims[w], ("not full", w, total, dims[w]))
        if w in data_lift and w >= 5:
            require(report.get(3, 0) == data_lift[w][2], ("triple span", w))
        result[w] = report
    print("PASS: all weights through", limit, "mod", prime, "grid", grid, "seed", seed, flush=True)
    return result


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--weight", type=int, default=42)
    ap.add_argument("--grid", type=int, default=16)
    ap.add_argument("--primes", type=int, nargs="+", default=[1000033])
    ap.add_argument("--seed", type=int, default=424216)
    ap.add_argument("--compact", action="store_true", help="one ordering and reduced memory")
    opts = ap.parse_args()
    require(12 <= opts.weight <= 50 and 8 <= opts.grid <= 18, "demo size")
    data = common_data(opts.weight)
    previous = None
    for i, prime in enumerate(opts.primes):
        got = certify(opts.weight, opts.grid, prime, opts.seed+i, data, opts.compact)
        require(previous is None or got == previous, "prime mismatch")
        previous = got


if __name__ == "__main__":
    main()
