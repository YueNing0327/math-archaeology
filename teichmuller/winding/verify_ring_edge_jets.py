"""Direct polynomial certificates for ring-edge-jets.md (standard library).

Run with --json to export all rational coefficients.  A monomial (1,1,4)
stands for X_1^2 X_4; () stands for 1.  No interpolation or numerical fit.
The analytic asymptotics and the motivic interpretation are separate.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import json
from math import comb, lcm
import sys

from generate_ring_edge_zeta import stuffle
import verify_ring_edge_shuffle as ds


def require(ok, context):
    if not ok:
        raise ArithmeticError(context)


# Binary words run from left to right in strict descending index convention.
# First compute the regularized coefficients of a length-3 or length-5 cut.
@lru_cache(None)
def primitive(weight):
    require(weight in (3, 5), weight)
    coordinates, _ = ds.build(weight)
    return {u: row.get(((weight,),), Q(0)) for u, row in coordinates.items()}


@lru_cache(None)
def regular(binary):
    if binary.startswith("0") and binary.endswith("1"):
        return primitive(len(binary))[ds.decode(binary)]
    # Shuffle with a single letter whose regularized integral is zero.
    if binary.startswith("1"):
        items = ds.shuffle("1", binary[1:])
    else:
        items = ds.shuffle("0", binary[:-1])
    row = dict(items)
    multiplicity = row.pop(binary)
    return -sum(c*regular(word) for word, c in row.items())/Q(multiplicity)


@lru_cache(None)
def peel(binary, cuts):
    """Apply the leftmost requested partial derivative FIRST."""
    if not cuts:
        return Q(int(binary == ""))
    size = cuts[0]
    extended = "1"+binary+"0"
    result = Q(0)
    for j in range(len(binary)-size+1):
        left, right = extended[j], extended[j+size+1]
        if left == right:
            continue
        word = binary[j:j+size]
        value = regular(word) if left == "1" else -regular(word[::-1])
        if value:
            result += value*peel(binary[:j]+binary[j+size:], cuts[1:])
    return result


@lru_cache(None)
def projection(word):
    """On homogeneous input use D3, D8, or D11=D8 after partial_3."""
    weight = sum(word)
    binary = ds.encode(word)
    if weight == 3:
        return peel(binary, (3,))
    require(weight in (8, 11), ("unexpected weight", weight))
    prefix = () if weight == 8 else (3,)
    return (peel(binary, prefix+(3, 5))-peel(binary, prefix+(5, 3)))/5


def check_projections():
    for word in ds.words(8):
        require(projection(word) == ds.witness({word: 1}), ("cut order", word))
    for w in (3, 8, 11):
        require(projection((w,)) == int(w == 3), ("single", w))
        for i in range(2, w//2+1):
            for a, b in product(ds.words(i), ds.words(w-i)):
                value = sum(c*projection(word) for word, c in stuffle(a, b))
                expected = projection(a)*projection(b) if (i, w-i) == (3, 8) else 0
                require(value == expected, ("product", a, b))


# A local expression maps (p, word, monomial) to an INTEGER, denoting
# j^(-p) H_{j-1}(word) multiplied by the corresponding product of X_r.
ONE = {(0, (), ()): 1}


@lru_cache(None)
def merge(a, b):
    return tuple(sorted(a+b))


def collect(target, row, scale=1, monomial=()):
    for (p, word, powers), c in row.items():
        key = (p, word, merge(monomial, powers))
        value = target.get(key, 0)+scale*c
        if value:
            target[key] = value
        else:
            target.pop(key, None)


def multiply(a, b):
    out = {}
    for (p, left, u), x in a.items():
        for (q, right, v), y in b.items():
            coefficient, monomial = x*y, merge(u, v)
            for word, count in stuffle(left, right):
                key = (p+q, word, monomial)
                out[key] = out.get(key, 0)+coefficient*count
    return {k: v for k, v in out.items() if v}


def prefix(row):
    require(all(p >= 1 for p, _, _ in row), "prefix requires positive exponents")
    return {(0, (p,)+word, mono): v for (p, word, mono), v in row.items()}


def divide_by_j(row):
    return {(p+1, word, mono): v for (p, word, mono), v in row.items()}


def check_grading(row, order, weight, min_power):
    for (p, word, mono), c in row.items():
        require(p >= min_power and p+sum(word) == weight and sum(mono) == order,
                ("grading", order, weight, p, word, mono))
        require(type(c) is int and c, ("nonintegral numerator", c))


def extract(row, degree, weight, denominator=1, *, reader=projection, min_power=2):
    """Sum over j and project the full word, keeping monomials distinct."""
    check_grading(row, degree, weight, min_power)
    out = Counter()
    for (p, word, mono), c in row.items():
        out[mono] += reader((p,)+word)*c
    return {mono: value/denominator for mono, value in out.items() if value}


def generate(weight, *, reader=projection, check_primitive=False):
    """Return (F_w,G_{w,0},...,G_{w,w-2}) as exact polynomial dictionaries."""
    if reader is projection:
        require(weight in (3, 8, 11), weight)
    # sigma(q) = 1 + sum_r X_r e^r q^r.  Its reciprocal has the same grading.
    positions, steps, offset, inverse = [], [], [], []
    reciprocal = [{(): 1}]

    @lru_cache(None)
    def monomial(a, b, n):
        """[e^n] q_j^a d_j^b, requested only for known coefficients."""
        if not (a or b):
            return ONE if n == 0 else {}
        if a+b == 1:
            return (positions if a else steps)[n]
        base, r, s = (steps, a, b-1) if b else (positions, a-1, b)
        row = {}
        for i in range(n+1):
            collect(row, multiply(base[i], monomial(r, s, n-i)))
        return row

    for n in range(weight):
        # Offset P_j-j: sum the jumps with initial value -e X_1.
        jump = {}
        for r in range(2, n+1):
            for ell in range(2, r+1):
                collect(jump, monomial(r-ell, ell-1, n-r),
                        -(ell-1)*comb(r, ell), (r,))
        deviation = prefix(jump)
        if n == 1:
            collect(deviation, ONE, -1, (1,))
        check_grading(deviation, n, n-1, 0)
        offset.append(deviation)

        # P_j d_j = sigma(q_j), P_j * inverse = 1, q_{j+1}-q_j = d_j.
        step, inv = {}, ONE.copy() if not n else {}
        for r in range(n+1):
            collect(step, monomial(r, 0, n-r), 1, (r,) if r else ())
        for r in range(1, n+1):
            collect(step, multiply(offset[r], steps[n-r]), -1)
            collect(inv, multiply(offset[r], inverse[n-r]), -1)
        steps.append(divide_by_j(step))
        inverse.append(divide_by_j(inv))
        positions.append(prefix(steps[n]))
        check_grading(steps[n], n, n+1, 1)
        check_grading(inverse[n], n, n+1, 1)
        check_grading(positions[n], n, n+1, 0)
        if n:
            series = Counter()
            for r in range(1, n+1):
                for mono, c in reciprocal[n-r].items():
                    series[merge((r,), mono)] -= c
            reciprocal.append(series)

    # F_w: integrate the reciprocal series at degree w-1.  The factor
    # lcm(1,...,w) clears all integrals of powers of the step parameter.
    scale = lcm(*range(1, weight+1))
    correction = {}
    collect(correction, inverse[-1], scale)
    for r in range(1, weight):
        row = {}
        for ell in range(1, r+1):
            collect(row, monomial(r-ell, ell+1, weight-1-r),
                    comb(r, ell)*(scale//(ell+1)))
        for mono, c in reciprocal[r].items():
            collect(correction, row, c, mono)
    coefficients = [extract(correction, weight-1, weight, scale, reader=reader)]
    if check_primitive:
        # Only for a Lie reader that kills singles; steps can start with 1.
        position = extract(steps[-1], weight-1, weight, reader=reader, min_power=1)
        require(coefficients[0] == position, ("telescoping primitive", weight))

    # G_{w,p}: coefficient of y^p in the gap source. Its explicit factor
    # e^p is not part of the degree in X.
    for p in range(weight-1):
        row = {}
        for ell in range(p+1):
            collect(row, monomial(p-ell, ell+2, weight-2-p),
                    (ell+1)*comb(p+3, p-ell))
        coefficients.append(extract(row, weight-2-p, weight, reader=reader))
    monomial.cache_clear()
    return tuple(coefficients)


def partitions(total, minimum=1):
    if total == 0:
        yield ()
    for r in range(minimum, total+1):
        for rest in partitions(total-r, r):
            yield (r,)+rest


def verify(weight, polynomials):
    expected_counts = {
        3:  (2, 1, 1),
        8:  (11, 11, 7, 5, 3, 2, 1, 1),
        11: (36, 30, 22, 15, 11, 7, 5, 3, 2, 1, 1),
    }
    counts = tuple(map(len, polynomials))
    require(counts == expected_counts[weight], ("counts", weight, counts))
    first, *sources = polynomials
    if weight == 3:
        require(first == {(1, 1): Q(1, 3), (2,): Q(-1, 3)}, "mixed F3")
        require(sources == [{(1,): Q(4)}, {(): Q(6)}], "G3")
    else:
        support = {m for m in partitions(weight-1) if max(m) >= 3}
        require(set(first) == support, ("F support", weight))
        require(all(c < 0 for c in first.values()), ("F sign", weight))
        expected = {8: (Q(-156, 5), Q(1866, 5), Q(-731, 2)),
                    11: (Q(-6017), Q(674388, 5), Q(-1764372, 5))}
        require((first[weight-1,], sources[-1][()], sum(first.values())) == expected[weight],
                ("extremes and sum", weight))
    for p, row in enumerate(sources):
        require(set(row) == set(partitions(weight-2-p)), ("G support", weight, p))
    require(all(c > 0 for row in sources for c in row.values()), ("G sign", weight))

    # Verify the specialization at e=0 in the original X_r(e^2).
    values = [Q(1)]
    for r in range(1, weight):
        values.append(values[-1]*Q(2*r-1, 2*r))
    evaluation = Q(0)
    for mono, c in first.items():
        term = c
        for index in mono:
            term *= values[index]
        evaluation += term
    expected = {3: Q(-1, 24), 8: Q(-15921, 512), 11: Q(-426309909, 32768)}
    require(evaluation == expected[weight], ("leading F", weight, evaluation))


def main():
    parser = ArgumentParser(description="Verify symbolic jets for D3, D8 and D11.")
    parser.add_argument("--json", action="store_true",
                        help="write all monomials and rational coefficients to stdout")
    args = parser.parse_args()
    check_projections()
    stream = sys.stderr if args.json else sys.stdout
    table = {}
    for weight in (3, 8, 11):
        polys = generate(weight)
        verify(weight, polys)
        counts = ", ".join(str(len(row)) for row in polys[1:])
        sign = "mixed" if weight == 3 else "strictly negative"
        print(f"D{weight}: F {len(polys[0])} ({sign}); G [{counts}] (strictly positive).",
              file=stream)
        if args.json:
            table[weight] = {
                ("F" if i == 0 else f"G{i-1}"): [
                    {"monomial": mono, "coefficient": str(c)}
                    for mono, c in sorted(poly.items())]
                for i, poly in enumerate(polys)}
    if args.json:
        print(json.dumps(table, indent=2))
    print("PASS: cuts, product rules, gradings, signs, and leading values.", file=stream)


if __name__ == "__main__":
    main()
