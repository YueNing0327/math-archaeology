"""Fixed-content prefix differences in the original Airy transfer (exact checks)."""
from collections import defaultdict
from functools import lru_cache
from math import comb, factorial
from fractions import Fraction

from verify_ring_clock_airy import column, words, det, induction, differences, dot, Transfer
from verify_ring_order_geometry import integer_basis
from verify_ring_edge_depth_finite import require


def info(p):
    groups = defaultdict(list)
    for w in words(p, 3):
        groups[len(w)].append(w)
    return [(w, group[0]) for group in groups.values() for w in group[1:]]


def make_pairs(a, b):
    return [(u, v) for u, v in info(2*a+3*b) if len(u) == a+b]


def matrix(h, p, pairs):
    # Only the low-degree columns needed in the minor. Rows are differences.
    r = len(pairs)
    @lru_cache(None)
    def evaluate(w):
        if not w:
            return (1,)*(r+p)
        k = w[-1]
        previous = evaluate(w[:-1])
        u = p-sum(w)
        row = []
        for j in range(r+u):
            c = column(h+u, k, j)
            row.append(sum(c[i]*previous[i] for i in range(max(0, j-k), len(c))))
        return tuple(row)

    rows = [[x-y for x, y in zip(evaluate(a), evaluate(b))] for a, b in pairs]
    evaluate.cache_clear()
    return rows


def certify(values, context):
    # Newton polynomial evaluated at h=1, ..., D+1. Check every positive h.
    a = differences(values)
    while a and not a[-1]:
        a.pop()
    require(a, ("identically zero determinant", context))
    bound = 2**20
    tail = [sum(a[k]*comb(bound-1, k-j) for k in range(j, len(a)))
            for j in range(len(a))]
    require(all(x*tail[0] > 0 for x in tail), ("Newton tail", context))

    # Shortlist possible roots in [1, bound) via necessary congruences.
    # All residue calculations use the binomial expansion, prime > degree.
    candidates = None
    for prime in (1009, 1013, 1019):
        require(prime > len(a), ("modulus too small", context))
        coeff = [x % prime for x in a]
        if not any(coeff):
            continue
        bad = set()
        for h in range(1, prime+1):
            if not coeff[0]:
                bad.add(h % prime)
            coeff = [(x+y) % prime for x, y in zip(coeff, coeff[1:]+[0])]
        if candidates is None:
            candidates = [h for res in bad for h in range(res or prime, bound, prime)]
        else:
            candidates = [h for h in candidates if h % prime in bad]
        if not candidates:
            break
    require(candidates is not None, ("all primes degenerate", context))
    for h in candidates:
        require(sum(x*comb(h-1, j) for j, x in enumerate(a)) != 0, ("root", context, h))
    print("PASS:", context, "degree", len(a)-1, "exact survivors", len(candidates), flush=True)


# Row indices start at zero, after dropping the reference word in each group.
SEEDS = {
    (4, 2): [i for i in range(14) if i != 7],
    (3, 3): list(range(14)),
    (5, 2): [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 14, 15, 16, 17],
    (4, 3): list(range(14))+[19, 20],
    (3, 4): [2, 4, 7, 9, 10, 13, 15, 16, 18, 20, 22, 23, 25, 27, 30, 31, 32],
    (6, 2): [0, 1, 2, 3, 4, 7, 8, 10, 12, 14, 15, 16, 18, 19, 21, 22, 23],
    (2, 5): list(range(18)),
    (3, 5): [1, 3, 4, 8, 13, 14, 17, 20, 24, 32, 33, 34, 38, 40, 41, 45, 48, 49, 52, 53],
    (2, 6): [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 26],
}


def prefix_minor(p, pairs, context):
    r = len(pairs)
    degree = r*(p-2)-r*(r-1)//2
    values = [det(matrix(h, p, pairs)) for h in range(1, degree+3)]
    require(differences(values)[-1] == 0, ("degree bound", context))
    certify(values[:-1], context)


SMALL = [(a, b) for a in range(1, 5) for b in range(1, 5)
         if a <= 3*b and b <= 3*a and comb(a+b, a)-1 < 2*a+3*b-1]


def check_seeds():
    done = set()
    for p in range(5, 14):
        pairs = info(p)[:p-1]
        if pairs:
            prefix_minor(p, pairs, ("combined", p))
            done.add(tuple(pairs))
    for a, b in SMALL:
        pairs = make_pairs(a, b)
        if tuple(pairs) not in done:
            prefix_minor(2*a+3*b, pairs, ("small fixed", a, b))
    for (a, b), indices in SEEDS.items():
        p = 2*a+3*b
        pairs = make_pairs(a, b)
        require(len(indices) == p-1, (a, b, "row count"))
        prefix_minor(p, [pairs[i] for i in indices], ("fixed", a, b))


def compose(h, w, j):
    v = [0]*j+[1]
    for k in reversed(w):
        out = [0]*(len(v)+k-1)
        for i, x in enumerate(v):
            if x:
                for l, y in enumerate(column(h, k, i)):
                    out[l] += x*y
        h += k
        v = out
    return v


def block_minor(h, w):
    r = sum(w)
    rows = []
    for s in (w, w[::-1]):
        cols = [compose(h, s, j) for j in range(2*r)]
        rows.extend([[sum(x*comb(a, i) for a, x in enumerate(col)) for col in cols] for i in range(r)])
    return det(rows)


def check_induction():
    certify([det(induction(h)) for h in range(1, 16)], "combined extension")
    for w in ((2,3), (2,2,3), (2,3,3), (2,2,2,3), (2,3,3,3)):
        certify([block_minor(h, w) for h in range(1, 2*sum(w)**2+2)], ("fixed extension", w))


def inversions(w):
    return sum(k == 2 and l == 3 for i, k in enumerate(w) for l in w[i+1:])


def check_order():
    for p in range(5, 18):
        for h in (1, 11):
            @lru_cache(None)
            def read(w):
                return tuple(sum(compose(h, w, j)) for j in range(p+1))

            for u, v in info(p):
                a, b = u.count(2), u.count(3)
                delta = [x-y for x, y in zip(read(u), read(v))]
                expected = (Fraction(45, 64)*Fraction(-3, 4)**(p-3)*
                            (inversions(u)-inversions(v))/(2**(a-1)*6**(b-1)))
                for j in (p-2, p-1, p):
                    got = sum((-1)**(j-i)*comb(j, i)*delta[i] for i in range(j+1))
                    target = expected*16**p*factorial(j) if j == p-2 else 0
                    require(got == target, ("principal part", h, u, v, j, got, target))
            read.cache_clear()
    print("PASS: top three derivatives for all same-content differences through weight 17.")


def table_dot(n, p, t, suffix, pairs):
    rows = {}
    initial = Transfer(n+p).initial()
    for w in dict.fromkeys(x for pair in pairs for x in pair):
        v = initial
        rem = p+n
        for k in w:
            rem -= k
            v = t.forward(0, rem, k, v)
        rows[w] = [dot(v, col) for col in suffix]
    return [[x-y for x, y in zip(rows[a], rows[b])] for a, b in pairs]


def suffix_data(limit, t):
    suffix = [[], []]
    for n in range(2, limit+1):
        rows = [t.source(0, n)] if n <= 3 else []
        rows.extend(t.backward(0, n-k, k, v) for k in range(2, min(n, 3)+1) for v in suffix[n-k])
        suffix.append(integer_basis(rows))
    return suffix


def check_small():
    t = Transfer(40)
    suffix = suffix_data(23, t)
    for p in range(5, 17):
        groups = []
        if p < 13:
            groups.append(info(p))
        groups.extend(make_pairs(a, b) for a, b in SMALL if 2*a+3*b == p)
        for pairs in groups:
            for n in range(2, 24):
                r = len(integer_basis(table_dot(n, p, t, suffix[n], pairs)))
                require(r == min(len(pairs), len(suffix[n])), ("small cut", p, n, r))
    print("PASS: all remaining small cuts.")


def peaks():
    h = [1, 0, 1]
    for p in range(3, 101):
        h.append(h[p-2]+h[p-3])
    for W in range(5, 101):
        peak = 0
        for p in range(5, W-1):
            n = W-p
            length_count = p//2-(p+2)//3+1
            peak = max(peak, min(h[p]-length_count, p-1, h[n], max(1, 2*n//3-1)))
        if W in (76, 100):
            print("Peak at weight", W, peak)
        if W >= 33:
            require(peak == 2*W//5-1, ("peak", W, peak))


if __name__ == "__main__":
    check_order()
    check_small()
    peaks()
    check_induction()
    check_seeds()
