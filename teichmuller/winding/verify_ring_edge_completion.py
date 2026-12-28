"""Weight 49 and 50 completion. Based on verify_ring_diagonal_grid.py; see ring-edge-completion.md.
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
import verify_ring_gap_edge49 as edge
from verify_ring_diagonal_grid import common_data

require = exact.require


def multiply(left, right):
    # Both inputs were reduced modulo p. Binary64 computes the *integer*
    # dot products exactly: 256 * (1000033 - 1)^2 < 2^48.
    require(left.shape[1] <= 256, "product width")
    return (left.astype(np.float64) @ right.astype(np.float64)).astype(np.int64)


def witness(matrix, prime):
    """Exhibit one nonsingular minor using every row. Overwrite the matrix."""
    require(matrix.dtype == np.int64 and 2 <= prime <= 1000033, "input")
    m, n = matrix.shape
    require(0 < m <= n and m <= 12000, "size")
    cols = list(range(n))
    pivots = []
    for start in range(0, m, 256):
        step = min(256, m-start)
        panel = matrix[start:start+step] % prime
        width = min(len(cols), step*3//2+32)
        while True:
            red, rank = flint.nmod_mat(panel[:, cols[:width]].tolist(), prime).rref(inplace=True)
            if rank == step:
                break
            require(width < len(cols), ("not full", start, step, rank))
            width = min(len(cols), width*2)
        chosen = []
        j = 0
        for i in range(step):
            while j < width and not red[i, j]:
                j += 1
            require(j < width and red[i, j] == 1, "pivot")
            chosen.append(cols[j])
            j += 1
        block = flint.nmod_mat(panel[:, chosen].tolist(), prime)
        inverse = np.array(block.inv().tolist(), dtype=np.int64)
        reduced = multiply(inverse, panel) % prime
        require(np.array_equal(reduced[:, chosen], np.eye(step, dtype=np.int64)), "inverse")
        pivots.extend(chosen)
        removed = set(chosen)
        cols = [j for j in cols if j not in removed]
        tail = matrix[start+step:]
        # The lazily reduced tail fits in int64: p + m * (p-1)^2 < 2^54.
        for a in range(0, len(tail), 1024):
            rows = tail[a:a+1024]
            old = rows[:, chosen] % prime
            rows -= multiply(old, reduced)
    require(len(set(pivots)) == m, "distinct pivots")
    return pivots


def sample_plan(limit):
    # A convenient forecast only, used solely to decide how many rows to
    # sample. There is no upper bound or generation conjecture in the proof.
    terms = {(w, 1): 1 for w in range(3, limit+1, 2)}
    for w in range(12, limit+1, 2):
        c = sum((w-12-i) % 6 == 0 for i in range(0, w-11, 4))
        terms[w, 2], terms[w, 4] = -c, c
    log_derivative = defaultdict(int)
    plan = defaultdict(int)
    for w in range(3, limit+1):
        for d in range(2-w%2, w//3+1, 2):
            x = w * terms.get((w, d), 0)
            x += sum(c * log_derivative[w-a, d-b] for (a, b), c in terms.items())
            log_derivative[w, d] = x
            lower = sum((w//k) * plan[w//k, d//k]
                        for k in range(2, d+1) if w%k == d%k == 0)
            plan[w, d] = (x-lower)//w
    return plan


def check_edges(result):
    """Compare proved top cells with three independent free-subalgebra counts."""
    words = [1]
    logarithm = [4]
    lie = [0]
    count = 0
    for d in range(1, 17):
        words.append(words[d-1] + (words[d-4] if d >= 4 else 0))
        logarithm.append(logarithm[d-1]+logarithm[d-4] if d >= 4 else 1)
        new = logarithm[d] - sum(i*lie[i] for i in range(1, d) if d % i == 0)
        require(new % d == 0, "free Lie dimension")
        lie.append(new//d)
        pairs = sum(words[i]*words[d-2-i] for i in range(d-1))
        if d % 2 == 0:
            pairs -= words[(d-2)//2]
        require(pairs % 2 == 0, "pair count")
        for offset, expected in enumerate((lie[d], words[d-1], words[d]+pairs//2)):
            w = 3*d+2*offset
            if w in result:
                require(result[w][d] == expected, ("top", w, d, expected))
                count += 1
    print("Top cells checked:", count, flush=True)


def certify(limit, prime, seed, data, direct=False):
    require(1000000 <= prime <= 1000033 and all(prime % j for j in range(2, isqrt(prime)+1)), "prime")
    require(limit in (49, 50), "limit")
    grid = 18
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
        if limit == 50:
            for i in (0, 2, 4, 6):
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
        # <= 4 must be retained on the larger grid to reach the last cells.
        total = len(points(d)) if w-3*d <= 8 else comb(grid, d+1)
        count = min(size+6, total, expected+4 if final else size+6) if direct else expected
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
        if final and direct:
            rank = flint.nmod_mat(matrix.T.tolist(), prime).rank()
            require(rank == expected, ("direct rank", w, d, rank, expected))
            return range(rank)
        if direct or count <= 256:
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
        if w == 48 or (w == 47 and limit == 49):
            continue
        report = {}
        for d in range(2-w % 2, w//3+1, 2):
            if w == 49 and d == 15:
                table = edge.generators()
                markers = {"E": edge.relation(table, [(3, 9, 1), (5, 7, -3)], 144),
                           "F": edge.relation(table, [(3, 13, 2), (5, 11, -7), (7, 9, 11)], 288)}
                edge.certify(prime, seed+1, markers)
                report[d] = 225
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
            reduced = keep_basis(w, d, candidates, pairs, w >= 49)
            if w >= 45:
                print("block", w, d, "rank", len(reduced), flush=True)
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
    check_edges(result)
    print("PASS: reduced test at", limit, "mod", prime, "grid", grid, "seed", seed, flush=True)
    return result


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--weight", type=int, choices=(49, 50), default=50)
    ap.add_argument("--primes", type=int, nargs="+", default=[1000003])
    ap.add_argument("--seed", type=int, default=49015)
    ap.add_argument("--direct", action="store_true", help="use FLINT for all elimination")
    opts = ap.parse_args()
    data = common_data(opts.weight)
    previous = None
    for i, prime in enumerate(opts.primes):
        got = certify(opts.weight, prime, opts.seed+i, data, opts.direct)
        require(previous is None or got == previous, "prime mismatch")
        previous = got


if __name__ == "__main__":
    main()
