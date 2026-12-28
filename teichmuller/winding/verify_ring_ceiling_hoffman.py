"""Check the two-three Hoffman depth bound in ring-ceiling-hoffman.md.

Exact sparse integer arithmetic on short words and on the fourth-order
operator.  A modular full-column-rank test is a lower bound over Q.
The all-weight conclusion is proved separately in the note.
"""
from collections import Counter
from math import comb

import verify_ring_edge_depth_finite as cuts


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def clean(poly):
    return {key: value for key, value in poly.items() if value}


def wave(poly):
    # D_x^4+D_y^4+D_z^4-2 sum_{i<j} D_i^2 D_j^2.
    out = Counter()
    for powers, value in poly.items():
        for i in range(3):
            for j in range(i, 3):
                row = list(powers)
                c = value*(1 if i == j else -2)
                for k in (i, i, j, j):
                    c *= row[k]
                    row[k] -= 1
                if c:
                    out[tuple(row)] += c
    return clean(out)


def insertion(word, index):
    return Counter(word[:i]+(index,)+word[i:] for i in range(len(word)+1))


def merge(word, index):
    return Counter(word[:i]+(word[i]+index,)+word[i+1:] for i in range(len(word)))


def act(operator, vector, index):
    out = Counter()
    for word, value in vector.items():
        for term, c in operator(word, index).items():
            out[term] += value*c
    return out


def change_slots(poly, sign):
    # H(U+sign*T, T, V+sign*T) in descending coefficient degrees.
    out = Counter()
    for (a, b, c), value in poly.items():
        for i in range(a+1):
            for j in range(c+1):
                out[i, a-i+b+c-j, j] += (
                    value*comb(a, i)*comb(c, j)*sign**(a-i+c-j))
    return clean(out)


def short_words():
    detector = cuts.delta()

    def score(indices):
        return detector[cuts.bits(cuts.span.encode(indices))]

    def word(a, b, c):
        return (2,)*a+(3,)+(2,)*b+(3,)+(2,)*c

    for i in range(5):
        require(not score((2,)*i+(4,)+(2,)*(4-i)), ("merged 4", i))
    h = {(a, b, 3-a-b): score(word(a, b, 3-a-b))
         for a in range(4) for b in range(4-a)}
    require(any(h.values()), "weight 12 boundary should be nonzero")
    lowered = change_slots(h, 1)
    require(max(t for u, t, v in lowered) == 1, ("translation", lowered))
    require(change_slots(lowered, -1) == clean(h), "invertible coordinates")
    for k in range(1, 4):
        for a in range(4-k):
            for b in range(4-k-a):
                c = 3-k-a-b
                w = word(a, b, c)
                seq = Counter({w: 1})
                for i in (2, 3, 4):
                    x = act(merge, act(insertion, seq, 2), i)
                    x.subtract(act(insertion, act(merge, seq, i), 2))
                    require(clean(x) == clean(act(insertion, seq, 2+i)), ("comm", w, i))
                for _ in range(k):
                    seq = act(insertion, seq, 2)
                if 5-k < 4:
                    require(sum(c*score(t) for t, c in seq.items()) == 0, ("insertion", w))
    poly = {(2*a+1, 2*b+2, 2*c+1): value for (a, b, c), value in h.items()}
    require(not wave(poly), "direct wave equation")

    # Compare with the complete block polynomial divided by xyz(x-z).
    raw = Counter()
    for j, value in enumerate(detector):
        if not value:
            continue
        w = "0"+format(j, "012b")+"1"
        cuts_at = [i for i in range(1, 14) if w[i] == w[i-1]]
        if len(cuts_at) == 2:
            i, k = cuts_at
            raw[i-1, k-i-1, 14-k-1] += value*(-1)**j.bit_count()
    reduced = Counter()
    for i in range(11, 0, -1):
        for j in range(12-i):
            k = 11-i-j
            c = raw[i, j, k]
            reduced[i-1, j, k] += c
            raw[i, j, k] -= c
            raw[i-1, j, k+1] += c
    require(not clean(raw), "division remainder")
    require(not wave(reduced), "reduced wave equation")
    require(not any(c for (i, j, k), c in reduced.items() if not (i%2 or j%2 or k%2)),
            "all-even part")
    part = {p: c for p, c in clean(reduced).items() if p[0] % 2 and p[2] % 2}
    require(part in (clean(poly), {p: -c for p, c in clean(poly).items()}), "block slots")
    print("PASS: weight 12, 4096 binary words, two-three block projection and insertions.")


def matrix_check(m, kmax):
    # P=x*z*t^k*(u^i*v^j-u^j*v^i), t=y^2, u=x^2-t, v=z^2-t.
    # m here denotes M=w/2-2. Compute the operator in the original coordinates.
    p = 1000003
    pivots = {}
    columns = 0
    for k in range(1, kmax+1):
        for i in range((m-k+1)//2):
            j = m-k-i
            columns += 1
            candidate = change_slots({(i, k, j): 1, (j, k, i): -1}, -1)
            mapped = wave({(2*a+1, 2*b, 2*c+1): q for (a, b, c), q in candidate.items()})
            v = {row: q % p for row, q in mapped.items() if q % p}
            while v:
                pivot = max(v)
                factor = v[pivot]
                if pivot not in pivots:
                    inv = pow(factor, -1, p)
                    pivots[pivot] = {row: q*inv % p for row, q in v.items()}
                    break
                for row, q in pivots[pivot].items():
                    value = (v.get(row, 0)-factor*q) % p
                    if value:
                        v[row] = value
                    else:
                        v.pop(row, None)
    return columns, len(pivots)


def degree_checks():
    total = 0
    for m in range(3, 27):
        n, rank = matrix_check(m, (m-1)//2)
        require(n == rank, ("injective range", m, n, rank))
        total += n
    print("PASS: injective side M=3..26,", total, "independent columns.")
    for w in range(7, 501):
        upper = 2*(w//4)-2+w%2
        if w % 2 == 0:
            require(2*((w+4)//8) <= upper, ("two threes", w))
        for r in range(3, w//3+1):
            if (w-r) % 2:
                continue
            length = (w-r)//2
            require(length-(w-length)%2 <= upper, ("parity ceiling", w, r))
        for j in range(2, w-1):
            require((1 if j <= 6 else 2*(j//4)-2+j%2) <= upper, ("factors", w, j))
    print("PASS: rounding and product bounds through weight 500.")


if __name__ == "__main__":
    short_words()
    degree_checks()
