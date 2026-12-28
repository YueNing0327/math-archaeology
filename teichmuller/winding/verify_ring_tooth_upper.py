"""Exact word checks for ring-tooth-upper.md. Standard library only.

Check two different operations: shuffle-regularization of the inverse
prefix (before any MZV relations), and the primitive readings on the
original prefix. Neither calculation uses alternating MZV reductions.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import prod

import verify_ring_edge_depth_finite as finite
import verify_ring_edge_span as span


def require(test, detail):
    if not test:
        raise ArithmeticError(detail)


@cache
def regular(word):
    # The dual word ends in 0. Shuffle off any leading zeros.
    if word[0]:
        return {word: Q(1)}
    result = Counter()
    terms = Counter(span.interleavings(word[1:], (0,), False))
    factor = terms.pop(word)
    for shorter, t in terms.items():
        for key, coefficient in regular(shorter).items():
            result[key] -= Q(t, factor)*coefficient
    return {k: v for k, v in result.items() if v}


def verify_dual():
    total = 0
    for w in range(2, 11):
        words = list(span.admissible(w))
        duals = [(span.decode(span.dual(word)), regular(word))
                 for word in product((0, 1), repeat=w)
                 if word[-1] == 0 and any(word) and span.dual(word)[1] == 0]
        # Equivalently: the last descending index on the pre-dual side
        # must be >=2, and the first is allowed to be 1.
        require(len(duals) == 2**(w-2), ("word count", w))
        for t, v in ((0, 0), (1, 0), (2, -1), (1, 2), (3, 1), (-2, 3)):
            h, p = t*v, t*(v-1)
            def inner(k):
                return -2*(-h)**(k-1)-(p*(-h)**(k-2) if k >= 2 else 0)
            observed = Counter()
            for indices, row in duals:
                *prefix, last = indices
                c = prod(inner(k) for k in prefix)*(-h)**(last-2)
                for key, q in row.items():
                    observed[key] += q*c
            for word in words:
                indices = span.decode(word)
                d, q = len(indices), indices.count(1)
                expected = ((indices[0]-1)*2**(w-2*d+q)*t**(d-1)
                            * (1-v)**(d-1-q)*(-v)**q)
                require(observed[word] == expected, ("inverse prefix", w, word, t, v))
                total += 1
    print("PASS:", total, "convergent coefficients after duality and shuffle")


def poly_product(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            out[i+j] += u*v
    return out


def raw_tables(w, v):
    # H[k] and R[k] for the geometric generator as polynomials in t.
    first = [[0], [0], [1]]
    inner = [[1], [2]]
    for table in (first, inner):
        while len(table) <= w:
            a, b = table[-1], table[-2]
            values = [0]*(len(a)+1)
            for j, c in enumerate(a):
                values[j] += 2*c
                values[j+1] -= v*c
            for j, c in enumerate(b):
                values[j+1] += (v-1)*c
            while len(values) > 1 and not values[-1]:
                values.pop()
            table.append(values)
    return first, inner


def read_raw(table, w, d, scalar, denom):
    # The result before transformation is compared directly at t^(d-1).
    # Each v here is an exact integer; this is not numerical zeta fitting.
    for v in (-1, 0, 1, 2, 3):
        first, inner = raw_tables(w, v)
        val = 0
        for word in span.admissible(w):
            score = table[finite.bits(word)]
            if not score:
                continue
            k, *tail = span.decode(word)
            z = first[k]
            for j in tail:
                z = poly_product(z, inner[j])
            if len(z) >= d:
                val += z[d-1]*score
        target = scalar*2**(w-2*d)*(1-v)**(d-1)
        require(Q(val, denom) == target, ("raw", w, v, Q(val, denom), target))


def read_dual(table, w, d, scalar, denom):
    values = [Q(0)]*d
    for word in span.admissible(w):
        if sum(word) == d:
            seq = span.decode(word)
            values[seq.count(1)] += Q((seq[0]-1)*table[finite.bits(word)], denom)
    require(values == [scalar]+[0]*(d-1), ("dual", w, values))


def verify_chains():
    data = finite.delta()
    gaps = [0]*4
    for k, m in enumerate(data):
        if k.bit_count() == 4:
            parts = format(k, "012b").split("1")
            if len(parts[0]) == 0:
                gaps[parts[1:-1].count("")] += len(parts[-1])*m
    require(gaps == [-1382, 0, 0, 0], ("gaps", gaps))
    for y in product((0, 1), repeat=5):
        value = 0
        for k, m in enumerate(data):
            if k.bit_count() == 4 and m:
                parts = format(k, "012b").split("1")
                value += m*prod(x**len(gap) for x, gap in zip(y, parts))
        require(not value, ("Boolean value", y))
    for w, d, seed, denom, c in (
            (8, 2, finite.small_bracket(5, 3), 18, Q(2)),
            (10, 2, finite.small_bracket(7, 3), 16, Q(4)),
            (12, 4, data, 288, -Q(691, 144))):
        for j, table in enumerate((seed, finite.extend(seed, w, last=True))):
            weight = w+3*j
            read_raw(table, weight, d+j, c, denom)
            read_dual(table, weight, d+j, c, denom)
            print("PASS: both primitive readings at weight", weight)


if __name__ == "__main__":
    verify_dual()
    verify_chains()
