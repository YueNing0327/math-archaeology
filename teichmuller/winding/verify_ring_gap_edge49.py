"""An explicit rank-225 lower bound at weight 49, depth 15. Not a full weight test.
Run with NumPy and python-flint. See ring-gap-edge49.md.
"""
from functools import cache
from itertools import combinations
from math import isqrt
from random import Random

import numpy as np
from flint import nmod_mat

from verify_ring_gap_five_lift import generators, relation, require


@cache
def words(n):
    if n == 0:
        return ("",)
    return tuple(c+w for c, k in (("X", 1), ("E", 4)) if n >= k for w in words(n-k))


@cache
def depth(w):
    return sum(4 if c in "EF" else 1 for c in w)


def certify(prime, seed, symbols, sparse=False):
    require(10**6 <= prime < 2*10**6 and
            all(prime % i for i in range(2, isqrt(prime)+1)), "modulus")
    rng = Random(seed)
    if sparse:
        values = [0]+rng.sample(range(1, prime), 8)
        top, stops = [], []
        for n, size in ((2, 90), (3, 360), (4, 600), (5, 420)):
            for _ in range(size):
                slot = [0]*16
                for j, label in zip(sorted(rng.sample(range(16), n)), sorted(rng.sample(range(1, 9), n))):
                    slot[j] = label
                top.append(tuple(slot))
            stops.append(len(top))
        # Keep only the subsequences needed for these actual sparse probes.
        levels = {15: top}
        for r in range(14, 0, -1):
            levels[r] = sorted({p[:i]+p[i+1:] for p in levels[r+1] for i in range(r+2)})
    else:
        values = rng.sample(range(prime), 18)

    @cache
    def grid(r):
        if sparse:
            return levels[r]
        return (list(combinations(range(18), r+1))
                + [(1, 0)+p for p in combinations(range(2, 18), r-1)])

    @cache
    def addresses(r, s):
        # Direct non-cyclic Ihara insertions on a closed subsequence grid.
        left = {p: n for n, p in enumerate(grid(r))}
        right = {p: n for n, p in enumerate(grid(s))}
        rows = grid(r+s)
        result = []
        for i in range(s+1):
            a = np.array([left[p[i:i+r+1]] for p in rows], dtype=np.int32)
            b = np.array([right[p[:i+1]+p[i+r+1:]] for p in rows], dtype=np.int32)
            c = np.array([right[p[:i]+p[i+r:]] for p in rows], dtype=np.int32) if i else None
            result.append((a, b, c))
        return result

    def action(r, f, s, g):
        ans = np.zeros(len(grid(r+s)), dtype=np.int64)
        for a, b, c in addresses(r, s):
            ans += f[a]*(g[b] if c is None else g[b]-g[c])
        return ans

    def bracket(l, r):
        a, b = depth(l), depth(r)
        f, g = evaluate(l), evaluate(r)
        return (action(a, f, b, g)-action(b, g, a, f)) % prime

    coordinates = np.array([[values[j] for j in p] for p in grid(4)], dtype=np.int64).T
    powers = [np.ones_like(coordinates)]
    for _ in range(12):
        powers.append(powers[-1]*coordinates % prime)

    @cache
    def evaluate(w):
        if len(w) > 1:
            return bracket(w[0], w[1:])
        if w in "XYZ":
            exponent = {"X": 2, "Y": 4, "Z": 6}[w]
            return np.array([pow(values[i]-values[j], exponent, prime)
                             for i, j in grid(1)], dtype=np.int64)
        out = np.zeros(len(grid(4)), dtype=np.int64)
        for exps, coeff in symbols[w].items():
            term = np.full_like(out, coeff % prime)
            for i, n in enumerate(exps):
                if n:
                    term = term*powers[n][i] % prime
            out += term
        return out % prime

    z = [evaluate(w+"Z") for w in words(14)]
    f = [evaluate(w+"F") for w in words(11)]
    pairs = [bracket(a+"Y", b+"Y") for i in range(7)
             for a in words(i) for b in words(13-i)]
    require((len(z), len(f), len(pairs)) == (50, 19, 156), "counts")
    matrix = np.stack(z+f+pairs)
    if sparse:
        ranks = [nmod_mat(matrix[:, :m].tolist(), prime).rank() for m in stops]
        require(ranks == [3, 50, 178, 225], ("sparse ranks", ranks))
        print("PASS", prime, seed, "sparse sample ranks at 2,3,4,5 sites:", ranks)
    else:
        rank = nmod_mat(matrix.tolist(), prime).rank()
        require(matrix.shape == (225, 273) and rank == 225, ("rank", rank))
        print("PASS", prime, seed, "Z: 50, F: 19, YY: 156, joint rank", rank)
    addresses.cache_clear()
    evaluate.cache_clear()
    grid.cache_clear()


if __name__ == "__main__":
    table = generators()
    markers = {"E": relation(table, [(3, 9, 1), (5, 7, -3)], 144),
               "F": relation(table, [(3, 13, 2), (5, 11, -7), (7, 9, 11)], 288)}
    for p, seed in ((1000033, 49015), (1000003, 49016)):
        certify(p, seed, markers)
