"""Two modular lower bounds for N = 6. See ring-gap-six-seed.md.

Run python -B -O verify_ring_gap_six_seed.py (NumPy and python-flint).
No upper bound on polynomial rank is inferred from point evaluations.
"""
import argparse
from collections import Counter
from itertools import combinations
from math import comb, isqrt
from random import Random

import numpy as np
from flint import nmod_mat

from verify_ring_gap_four_seed import ihara


def require(condition, data):
    if not condition:
        raise ArithmeticError(data)


RELATIONS = {
    3: (1, -3),
    5: (2, -7, 11),
    6: (8, -25, 26),
}


def check_quadratics():
    # Homogeneous of degree 4+2N on (0,u,v); test the entire polynomial.
    for n, coefficients in RELATIONS.items():
        for u in range(5+2*n):
            require(sum(c*ihara((a, n-a), (0, u, 1))
                        for a, c in enumerate(coefficients)) == 0, ("relation", n, u))
    ihara.cache_clear()


def compositions(n, k):
    if not k:
        if not n:
            yield ()
        return
    for j in range(n+1):
        for tail in compositions(n-j, k-1):
            yield (j,)+tail


def ideal_bound(k, prime):
    # Count Lyndon words and project ordinary associative expansions to
    # their coordinates. Even a partial coordinate set gives a lower bound.
    words = [w for w in compositions(6, k)
             if all(w < w[j:]+w[:j] for j in range(1, k))]
    rows = []
    total = 0
    if k >= 2:
        for n, coefficients in RELATIONS.items():
            for outer in compositions(6-n, k-2):
                total += 1
                # Applied inside out: remove X^(i+1) H X^j R, i>=j,
                # paired by antisymmetry of [ad_X^i R, ad_X^j R].
                if n == 3 and 3 in outer and 2*outer.index(3) <= k-4:
                    continue
                terms = Counter()
                for a, c in enumerate(coefficients):
                    terms[(a, n-a)] += c
                    terms[(n-a, a)] -= c
                for i in outer:
                    result = Counter()
                    for w, c in terms.items():
                        if c:
                            result[(i,)+w] += c
                            result[w+(i,)] -= c
                    terms = result
                rows.append([terms[w] for w in words])
    require(total == comb(k, 3)+k-1, ("descendant count", k))
    lower = nmod_mat(rows, prime).rank() if rows else 0
    require(lower == len(rows) == total-max(0, (k-2)//2), ("ideal basis", k))
    return len(words), total, lower


def addresses(grid, k, values, previous, prime):
    # One row per ordered subsequence. Omit j from it to index the inner
    # polynomial; its coefficient is the difference of two incident edges.
    points = list(combinations(range(grid), k+1))
    if k > 1:
        omit = np.array([[previous[p[:j]+p[j+1:]] for p in points]
                         for j in range(k+1)], dtype=np.intp)
    else:
        omit = None
    coordinates = np.array([[values[j] for j in p] for p in points], dtype=np.int64).T
    edges = (coordinates-np.roll(coordinates, -1, axis=0))**2 % prime
    return {p: i for i, p in enumerate(points)}, omit, np.ascontiguousarray(edges)


def pivots(panel, prime):
    reduced, rank = nmod_mat(panel.T.tolist(), prime).rref(inplace=True)
    j = 0
    for i in range(rank):
        while j < panel.shape[0] and not reduced[i, j]:
            j += 1
        require(j < panel.shape[0] and reduced[i, j] == 1, ("pivot", i, j))
        yield j
        j += 1


def certify(limit, grid, prime, seed):
    require(100 <= prime <= 2000000 and all(prime % j for j in range(2, isqrt(prime)+1)),
            "invalid prime")
    require(1 <= limit <= 15 and limit < grid <= 20, "demo size")
    check_quadratics()
    rng = Random(seed)
    values = rng.sample(range(prime), grid)
    index = {}
    sectors = {}
    print("prime, grid, seed:", prime, grid, seed)
    print("length  free  descendants  ideal  image  grid_rows")
    for k in range(1, limit+1):
        if 2 <= k <= 5:
            old = list(index)
        index, omit, edges = addresses(grid, k, values, index, prime)
        size = len(index)
        free, descendants, ideal = ideal_bound(k, prime)
        require(size >= free-ideal, ("insufficient grid", k, size, free-ideal))
        powers = edges
        factors = []
        for _ in range(7):
            factors.append(np.roll(powers, 1, axis=0)-powers if k > 1 else powers[0])
            powers = powers * edges % prime

        def evaluate(pairs, subset=None):
            if subset is None:
                rows = np.empty((len(pairs), size), dtype=np.int64)
                maps, multipliers = omit, factors
            else:
                rows = np.empty((len(pairs), len(subset)), dtype=np.int64)
                maps = omit[:, subset]
                multipliers = [f[:, subset] for f in factors]
            for row, (outer, inner) in zip(rows, pairs):
                factor = multipliers[outer]
                np.multiply(factor[0], inner[maps[0]], out=row)
                for j in range(1, k+1):
                    row += factor[j]*inner[maps[j]]
                row %= prime
            return rows

        if 2 <= k <= 5:
            # Independent scalar check against both non-cyclic insertions.
            tail = (0,)*(k-2)+(1,)
            sites = np.array([0, size//2, size-1])
            inner = np.zeros(len(old), dtype=np.int64)
            points = list(index)
            for j in omit[:, sites].flat:
                inner[j] = ihara(tail, tuple(values[i] for i in old[j])) % prime
            sample = evaluate([(a, inner) for a in range(7)], sites)
            for a, row in enumerate(sample):
                for j, x in zip(sites, row):
                    point = tuple(values[i] for i in points[j])
                    require(x == ihara((a,)+tail, point) % prime, ("insertion", k, a, j))
            ihara.cache_clear()
            del old, points

        new = {}
        for n in range(7):
            if k == limit and n != 6:
                continue
            if k == 1:
                new[n] = factors[n][None, :]
                require(np.any(new[n]), ("generator", n))
                continue
            # The retained columns need not span the previous polynomial
            # space. Every candidate is an actual nested bracket.
            candidates = [(a, v) for a in range(n+1) for v in sectors[n-a]]
            if not candidates:
                new[n] = ()
                continue
            panel_size = min(size, len(candidates)+5)
            subset = np.array(rng.sample(range(size), panel_size), dtype=np.intp)
            sample = evaluate(candidates, subset)
            if n == 6 and k == limit:
                new[n] = range(nmod_mat(sample.tolist(), prime).rank())
            else:
                selected = [candidates[j] for j in pivots(sample, prime)]
                new[n] = evaluate(selected)
            del candidates, sample
        sectors = new
        image = len(new[6])
        print(f"{k:6} {free:5} {descendants:12} {ideal:6} {image:6} {size:10}", flush=True)
        require(image+ideal == free, ("not sharp", k, image, ideal, free))
    print("PASS: quadratic ideal equals the whole leading kernel for 1 <= k <=", limit)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=13)
    parser.add_argument("--grid", type=int, default=18)
    parser.add_argument("--prime", type=int, default=1000003)
    parser.add_argument("--seed", type=int, default=60613)
    options = parser.parse_args()
    certify(options.limit, options.grid, options.prime, options.seed)
