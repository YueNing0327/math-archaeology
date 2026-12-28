"""Two motivic MZV tests for the Airy edge (strict descending convention).

Uses the rational infinitesimal coaction of Brown, not period fitting.
This tests natural motivic lifts. It cannot prove injectivity of the
period map. See ring-edge-motivic.md for the conventions and proof.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, prod

import generate_ring_edge_zeta as sparse
import generate_ring_edge_powers as powers


def require(condition, *context):
    if not condition:
        raise ArithmeticError(context)


def binary(word):
    return "".join("1"+"0"*(j-1) for j in reversed(word))


def dual(s):
    return s[::-1].translate(str.maketrans("01", "10"))


@lru_cache(None)
def primitive(s):
    """Coefficient of the odd single zeta in I(0;s;1), modulo products."""
    require(len(s) in (3, 5), s)
    if s[0] == "0":
        k = len(s)-len(s.lstrip("0"))
        t = s[1:]
        return -sum((primitive(t[:i]+"0"+t[i:])
                     for i in range(k, len(t)+1)), Q(0))/k
    if s[-1] == "1" or s.count("1") > s.count("0"):
        return -primitive(dual(s))
    word = tuple(len(x)+1 for x in s.split("1")[1:])[::-1]
    if len(word) == 1:
        return -Q(1)
    return {(3, 2): Q(-11, 2), (2, 3): Q(9, 2), (4, 1): Q(2)}[word]


def cuts(s, k):
    for i in range(len(s)-k+1):
        x = s[i-1] if i else "0"
        y = s[i+k] if i+k < len(s) else "1"
        if x == y:
            continue
        t = s[i:i+k]
        c = primitive(t) if x == "0" else -primitive(t[::-1])
        if c:
            yield s[:i]+s[i+k:], c


@lru_cache(None)
def successive(s, lengths):
    if len(lengths) == 1:
        require(len(s) == lengths[0], s)
        return primitive(s)
    return sum((c*successive(t, lengths[1:])
                for t, c in cuts(s, lengths[0])), Q(0))


@lru_cache(None)
def chi(word, weight):
    if sum(word) != weight:
        return Q(0)
    s = binary(word)
    if weight == 3:
        z = primitive(s)
    elif weight == 8:
        z = (successive(s, (3, 5))-successive(s, (5, 3)))/5
    else:
        require(weight == 11, weight)
        # Apply partial_3 FIRST.  This is not a triple commutator.
        z = (successive(s, (3, 3, 5))-successive(s, (3, 5, 3)))/5
    return (-1)**len(word)*z


def apply(row, weight):
    return sum((c*chi(w, weight) for w, c in row.items()), Q(0))


def partitions(k, least=2):
    """Monomial labels omitting the power of X1; include all weights <= k."""
    yield ()
    for r in range(least, k+1):
        for rest in partitions(k-r, r):
            yield (r,)+rest


def evaluate_jet(k, t):
    """Numerical rational evaluation of a universal jet, not interpolation yet.

    sigma=1+sum t[r]*(e*q)^r. Work in truncated harmonic words; only
    project the requested final weight. Integer arithmetic until projection.
    """
    require(t[0] == t[1] == 1, "normalization")
    weight = k+1
    one = {(0,): 1}
    x, gap, offset, inv, reciprocal = [], [], [], [], [1]
    add, mul = sparse.collect, sparse.multiply

    @lru_cache(None)
    def monomial(a, b, n):
        if a+b == 0:
            return one if n == 0 else {}
        if a+b == 1:
            return (x if a else gap)[n]
        base = gap if b else x
        r, s = (a, b-1) if b else (a-1, b)
        row = {}
        for j in range(n+1):
            add(row, mul(base[j], monomial(r, s, n-j)))
        return row

    for n in range(k+1):
        jump = {}
        for r in range(2, n+1):
            if not t[r]:
                continue
            for l in range(2, r+1):
                add(jump, monomial(r-l, l-1, n-r), -t[r]*(l-1)*comb(r, l))
        p = sparse.prefix(jump)
        if n == 1:
            add(p, one, -t[1])
        offset.append(p)
        h = one.copy() if n == 0 else {}
        d = h.copy()
        for j in range(1, n+1):
            add(h, mul(offset[j], inv[n-j]), -1)
            add(d, mul(offset[j], gap[n-j]), -1)
            if t[j]:
                add(d, monomial(j, 0, n-j), t[j])
        inv.append(sparse.over_j(h))
        gap.append(sparse.over_j(d))
        x.append(sparse.prefix(gap[n]))
        if n:
            reciprocal.append(-sum(t[j]*reciprocal[n-j] for j in range(1, n+1)))

    @lru_cache(None)
    def projected(a, b, n):
        return apply(monomial(a, b, n), weight)

    # (q+d)^(r+1)-q^(r+1), after dividing by r+1, minus the left endpoint.
    answer = apply(inv[k], weight)
    for r in range(1, k+1):
        if reciprocal[r]:
            for l in range(1, r+1):
                answer += (Q(reciprocal[r]*comb(r+1, l+1), r+1)
                           * projected(r-l, l+1, k-r))
    # Independent binomial convolution of the two pole factors.
    result = [answer]
    for p in range(k):
        total = Q(0)
        for r in range(p+1):
            for l in range(r+1):
                total += ((p-r+1)*(r+1)*comb(r, l)
                          * projected(p-l, l+2, k-1-p))
        result.append(total)
    projected.cache_clear()
    monomial.cache_clear()
    return result


def recover(samples, degree, column):
    # Use the lower-set grid of multiplicity vectors. Nonsingularity is
    # checked over Q, so the test covers the full polynomial, not just samples.
    labels = sorted(partitions(degree), key=lambda p: (sum(p), p))
    rows = []
    for p in labels:
        t, outputs = samples[p]
        rows.append([Q(prod(t[j] for j in w)) for w in labels]+[outputs[column]])
    for i in range(len(labels)):
        pivot = rows[i][i]
        require(pivot, "singular interpolation grid", degree, i)
        rows[i] = [a/pivot for a in rows[i]]
        for j in range(len(labels)):
            if j != i and rows[j][i]:
                rows[j] = [a-rows[j][i]*b for a, b in zip(rows[j], rows[i])]
    return {(1,)*(degree-sum(w))+w: row[-1] for w, row in zip(labels, rows)}


def tables(k):
    samples = {}
    for p in partitions(k):
        t = [1, 1]+[p.count(j) for j in range(2, k+1)]
        samples[p] = t, evaluate_jet(k, t)
    result = [recover(samples, k-i, i) for i in range(k+1)]
    # Check unused data, in particular the gap polynomials of lower degrees.
    for t, expected in samples.values():
        for row, target in zip(result, expected):
            actual = sum(c*prod(t[j] for j in w) for w, c in row.items())
            require(actual == target, "interpolation", k, target)
    return result


def signs(k, data):
    f, *gap = data
    if k == 2:
        require(f == {(1, 1): Q(1, 3), (2,): Q(-1, 3)}, "D3")
        require(gap == [{(1,): 4}, {(): 6}], "gap D3")
    else:
        for word, factor in f.items():
            require(factor < 0 if max(word) >= 3 else factor == 0, word, factor)
        require(all(v > 0 for poly in gap for v in poly.values()), "gap signs")
        require((f[k,], gap[-1][()]) == {
            7: (Q(-156, 5), Q(1866, 5)),
            10: (Q(-6017), Q(674388, 5))
        }[k], "extreme terms")
    print("D", k+1, ": F negative / total", sum(v < 0 for v in f.values()), "/", len(f),
          "; G positive counts", [len(poly) for poly in gap], flush=True)


def low_checks(order):
    require(chi((5, 3), 8) == 1 and chi((3, 5), 8) == -1, "Brown orientation")
    require(chi((3,), 3) == 1, "odd normalization")
    require(apply(powers.product({(5, 3): 1}, {(3,): 1}), 11) == 1,
            "D11 mixed terms")
    expected = {
        8: (Q(-15921, 512), Q(-79970, 2187), Q(1041269, 6561)),
        11: (Q(-426309909, 32768), Q(-114153483455, 15116544),
             Q(79400976121, 2125764)),
    }
    C = sparse.generate(order-1)
    a, b = powers.generate(order)
    for weight in (8, 11):
        if weight <= order:
            values = tuple(apply(seq[weight-offset], weight)
                           for seq, offset in ((C, 1), (a, 0), (b, 0)))
            require(values == expected[weight], "direct", values)
            print("Direct D", weight, *(str(v) for v in values), flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jets", action="store_true", help="print all jet coefficients")
    parser.add_argument("--short", action="store_true", help="skip weight 11")
    parser.add_argument("--cross", action="store_true", help="compare direct symbolic jets")
    args = parser.parse_args()
    low_checks(8 if args.short else 11)
    for k in ((2, 7) if args.short else (2, 7, 10)):
        data = tables(k)
        signs(k, data)
        if args.cross:
            import verify_ring_edge_jets as direct
            exact = direct.generate(k+1)
            recovered = [{m: c for m, c in row.items() if c} for row in data]
            require(list(exact) == recovered, "symbolic mismatch", k)
            print("Exact match:", sum(map(len, recovered)), "nonzero terms")
        if args.jets:
            for i, row in enumerate(data):
                print("F" if not i else "G"+str(i-1),
                      " ".join("*".join("X"+str(j) for j in word) + ":" + str(v)
                               for word, v in row.items()))
    print("PASS: rational cuts and interpolation, not numerical period independence.")


if __name__ == "__main__":
    main()
