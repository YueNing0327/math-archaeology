"""Exact head dictionaries and quadratic decoders for shared.md. Standard library.

Run: python -B kempe/curve-rank/shared.py
     python -B kempe/curve-rank/shared.py 7 --show
Inputs and results use coefficients in increasing degree; products i<=j are
ordered lexicographically. A coefficient on i<j is for h_i*h_j, not half of it.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import isqrt
from random import Random


def head_count(d):
    if not isinstance(d, int) or d < 0:
        raise ValueError("d must be a nonnegative integer")
    r = (isqrt(16*d+9)-1)//2
    return r + int(r*(r+1)//2 < 2*d+1)


def dimension_lower(d, s):
    """Lower bound for almost all ordered s-tuples (not every tuple)."""
    if not isinstance(s, int) or s < 1:
        raise ValueError("s must be a positive integer")
    return next(r for r in range(1, head_count(d)+1)
                if r*(d+1-r) + s*r*(r+1)//2 >= s*(2*d+1))


def monomial(d, power):
    return [int(i == power) for i in range(d+1)]


def from_support(d, *powers):
    return [int(i in powers) for i in range(d+1)]


def product(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i+j] += x*y
    return out


def pairs(heads):
    return list(combinations_with_replacement(range(len(heads)), 2))


def columns(heads):
    if not heads or not heads[0] or len({len(h) for h in heads}) != 1:
        raise ValueError("Give at least one head; pad all to length d+1.")
    return [product(heads[i], heads[j]) for i, j in pairs(heads)]


def modular_rank(cols, prime=1009):
    """A full modular rank certifies full rank over Q, not conversely."""
    basis = {}
    for col in cols:
        v = [x % prime for x in col]
        for i in range(len(v)):
            if v[i] == 0:
                continue
            if i not in basis:
                inv = pow(v[i], -1, prime)
                basis[i] = [x*inv % prime for x in v]
                break
            v = [(x-v[i]*y) % prime for x, y in zip(v, basis[i])]
    return len(basis)


def universal(d, trials=64):
    """Bounded deterministic search; all returned dictionaries are certified."""
    r = head_count(d)
    if d <= 2:
        return [monomial(d, i) for i in range(r)]
    if d == 7:
        return [from_support(7, *exps)
                for exps in [(0,), (2,), (6,), (1, 5), (4, 7)]]
    rng = Random(1877+100*d)
    for attempt in range(trials):
        base = 2 if attempt < trials//2 else r+2
        heads = [[rng.randrange(base) for _ in range(d+1)] for _ in range(r)]
        if modular_rank(columns(heads)) == 2*d+1:
            return heads
    raise RuntimeError("No certificate in this sample; increase trials. Not a lower bound.")


def decode(heads, targets):
    """Solve all f_i in span(h_j*h_k), or report a rank obstruction for THESE heads."""
    targets = list(targets)
    cols = columns(heads)
    m, q = len(cols[0]), len(cols)
    if any(len(g) > m for g in targets):
        raise ValueError("Targets must have degree <=2d.")
    targets = [list(map(F, g))+[F(0)]*(m-len(g)) for g in targets]
    rows = [list(map(F, row)) for row in zip(*(cols+targets))]
    pivots = []
    for j in range(q):
        i = len(pivots)
        pivot = next((k for k in range(i, m) if rows[k][j]), None)
        if pivot is None:
            continue
        rows[i], rows[pivot] = rows[pivot], rows[i]
        v = rows[i][j]
        rows[i] = [x/v for x in rows[i]]
        for k in range(m):
            if k != i and rows[k][j]:
                v = rows[k][j]
                rows[k] = [x-v*y for x, y in zip(rows[k], rows[i])]
        pivots.append(j)
    if any(any(row[q:]) for row in rows[len(pivots):]):
        raise ValueError("Chosen heads do not span all targets.")
    result = []
    for index, target in enumerate(targets):
        weights = [F(0)]*q
        for i, j in enumerate(pivots):
            weights[j] = rows[i][q+index]
        rebuilt = [sum(x*y for x, y in zip(weights, row)) for row in zip(*cols)]
        assert rebuilt == target
        result.append(weights)
    return result


def determinant(cols):
    """Exact determinant for a square integer witness."""
    n = len(cols)
    assert all(len(a) == n for a in cols)
    rows = [list(map(F, a)) for a in zip(*cols)]
    det = F(1)
    for i in range(n):
        pivot = next((j for j in range(i, n) if rows[j][i]), None)
        if pivot is None:
            return F(0)
        if i != pivot:
            rows[i], rows[pivot] = rows[pivot], rows[i]
            det = -det
        v = rows[i][i]
        det *= v
        for k in range(i+1, n):
            c = rows[k][i]/v
            rows[k] = [x-c*y for x, y in zip(rows[k], rows[i])]
    return det


def codimension_check(d):
    r, n = head_count(d), d+1
    for k in range(1, n+1):
        for p in range(max(0, r-(n-k)), min(r, k//2)+1):
            codim = (r-p)*(k-p)+p*(p+1)//2
            assert codim > min(2*d, 2*k-1)


def examples():
    # The adaptive cubic example and a three-output obstruction.
    heads = [from_support(3, 0, 3), monomial(3, 1), monomial(3, 2)]
    targets = [from_support(6, 0, i, 6) for i in (1, 5)]
    assert decode(heads, targets) == [[1, 1, 0, 0, -2, -1], [1, 0, 1, -1, -2, 0]]
    assert modular_rank(columns(heads)) == 6
    assert all(not {0, 1, 5, 6} <= {i+j for i in a for j in a}
               for a in combinations(range(4), 3))
    print("d=3: two cubic decoders reconstructed; no monomial triple covers them.")
    # Hyperplanes glued at 0 and infinity, conjugate points, and a double root.
    for d in range(3, 16):
        for g, p in [([0, 1, 0], from_support(d, 0, d)),
                     ([1, 0, 1], monomial(d, 0)),
                     ([0, 0, 1], from_support(d, 0, 1))]:
            heads = [product(g, monomial(d-2, i)) for i in range(d-1)] + [p]
            assert modular_rank(columns(heads)) == 2*d
        for a, b, c in combinations(range(d+1), 3):
            sums = {i+j for i, j in combinations_with_replacement((a, b, c), 2)}
            if c == d and b == d-1:
                assert len([k for k in sums if k >= 2]) >= 5
        heads = [monomial(d, i) for i in (0, 1, d-1, d)]
        decode(heads, [[1], [0, 1], monomial(2*d, 2*d-1)])
    print("d=3..15: 39 glued hyperplanes; degree obstruction and four-head witness.")
    heads = universal(7)
    assert determinant(columns(heads)) == 1
    weights = decode(heads, [monomial(14, i) for i in range(15)])
    assert all(x.denominator == 1 for row in weights for x in row)
    sets = [a for a in combinations(range(8), 5)
            if len({i+j for i in a for j in a}) == 15]
    assert not sets
    assert len({i+j for i in (0, 1, 3, 4, 6, 7) for j in (0, 1, 3, 4, 6, 7)}) == 15
    print("d=7: determinant +1, all 15 monomials recovered over Z; 0 of 56 pure five-head sets.")
    for d in range(101):
        codimension_check(d)
    for s in range(2, 41):
        threshold = 2*s**3-5*s**2+5*s-2
        assert dimension_lower(threshold, s) < 2*s
        assert dimension_lower(threshold+1, s) == 2*s
    for d in range(1, 51):
        assert modular_rank(columns(universal(d))) == 2*d+1
    print("Incidence count through d=100, packet thresholds s=2..40, universal bases d=1..50.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("d", type=int, nargs="?")
    parser.add_argument("--show", action="store_true", help="list all decoders of t^j")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Run without -O.")
    if args.d is None:
        examples()
    else:
        h = universal(args.d)
        print(f"d={args.d}, heads={len(h)}, product rank mod 1009={modular_rank(columns(h))}")
        for i, v in enumerate(h):
            print(f"h{i}:", *v)
        if args.show:
            answers = decode(h, [monomial(2*args.d, i) for i in range(2*args.d+1)])
            for k, row in enumerate(answers):
                print(f"t^{k}:", " ".join(f"({i},{j}):{x}" for (i,j), x in zip(pairs(h), row) if x))
