"""Small matrix certificates for ring-tooth-residue.md, all modulo 3.

The repeated states are complete matrices, not only scalar outputs.
No estimate for high weights is extrapolated from the jet checks.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb

import verify_ring_edge_depth_finite as cuts
import verify_ring_edge_jets as jets


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def residue(q):
    return q.numerator*pow(q.denominator, -1, 3) % 3


def mat(s):
    m = tuple(tuple(int(x) for x in row) for row in s.split("/"))
    require(all(len(row) == len(m) for row in m), ("non-square", s))
    return m


def zero(n):
    return ((0,)*n,)*n


def unit(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def plus(x, y, c=1):
    return tuple(tuple((a+c*b) % 3 for a, b in zip(u, v))
                 for u, v in zip(x, y))


def mul(x, y):
    return tuple(tuple(sum(a*b for a, b in zip(row, col)) % 3
                       for col in zip(*y)) for row in x)


def comm(x, y):
    return plus(mul(x, y), mul(y, x), -1)


def join(a, b, c, d):
    return tuple(r+s for r, s in zip(a+c, b+d))


@lru_cache(None)
def terms(weight):
    # Positive-form integrals, descending (reversed chronological) word.
    table = cuts.lifted(weight)
    denominator = 1 if weight == 3 else 18
    return [(format(i, f"0{weight}b")[::-1], residue(Q(c, denominator)))
            for i, c in enumerate(table) if c]


def polynomial(weight, a, b, alpha=None):
    n = len(a)
    t = zero(n)
    for word, c in terms(weight):
        if alpha is not None:
            i = word.index("1")
            word = word[i+1:]
            c = c*alpha**i % 3
        value = unit(n)
        for digit in word:
            value = mul(value, a if digit == "0" else b)
        t = plus(t, value, c)
    return t


def decompose(a, b, right):
    out = []
    for r, k in zip((3, 5), right):
        left = plus(polynomial(r, a, b), k, -1)
        require(comm(a, k) == comm(b, left) == zero(len(a)), ("gauge", r))
        out.append((left, k))
    return out


def cycle(generators, start, end, period):
    (m, k), (x, y) = generators
    states = []
    values = []
    for d in range(2, period+3):
        x, y = comm(m, x), comm(y, k)
        if d == period+2:
            require((x, y) == states[0], ("matrix cycle", period))
            break
        states.append((x, y))
        values.append((x[start][end]+y[start][end]) % 3)
    return tuple(values)


# Tail for 1/(1+z^3) and lead z^2/(1+z^3) on the a branch.
TAIL_A = mat("0100/0010/2000/0000")
TAIL_B = mat("0000/0000/2001/0000")


def endpoint(alpha):
    # Read the two terminal rows of the crossed block representation.
    a, b = TAIL_A, TAIL_B
    fields = []
    for r in (3, 5):
        l = polynomial(r, a, b)
        q = polynomial(r, a, b, alpha)
        block = join(plus(l, mul(q, b), -1), q, zero(4), l)
        fields.append((block, zero(8)))
    first = cycle(fields, 0, 7, 6)
    second = cycle(fields, 1, 7, 6)
    if not alpha:
        return second
    return tuple((-x-y) % 3 for x, y in zip(first, second))


GAP_A = mat("01001000/02002000/01000000/00100202/00000000/00001000/00000100/00000000")
GAP_B = mat("20000000/10100000/00200000/00000222/00200000/00010000/00000000/00000111")
GAP_K = (
    mat("20000000/02002000/01002000/12200002/00000000/00001000/00000101/00002000"),
    mat("00000000/00000000/22000000/12101200/00000000/00001000/21202002/22001000"),
)


def gap_rows():
    # Matrix identities for the five rational transitions in the note.
    rows = tuple(tuple(int(c) for c in s) for s in
                 ("00000010", "00000111", "00010222", "00100000", "10000000"))
    a, b = GAP_A, GAP_B
    c = unit(8)
    require(not any(mul((rows[0],), b)[0]) and all(not row[0] for row in a),
            "word filter")
    for k in range(1, 10):
        r, z2, z3 = (2 if k == 1 else int(k == 2)), int(k == 2), int(k == 3)
        x2 = (-1)**(k-2) if k >= 2 else 0
        x3 = (-1)**(k-3) if k >= 3 else 0
        trans = ((0, z2, z2, -z3, 0), (0, r, int(k <= 2), -z2-z3, 0),
                 (0, 0, r, 0, x3), (0, 0, 0, r, x2), (0, 0, 0, 0, (-1)**k))
        require(mul(rows, mul(c, b)) == mul(trans, rows), ("gap transition", k))
        c = mul(c, a)
        if k == 3:
            require(mul(c, a) == plus(zero(8), c, -1), "A^4=-A^3")


def matrix_checks():
    zz = zero(4)
    ca = decompose(TAIL_A, TAIL_B, (zz, zz))
    aa = cycle(ca, 1, 3, 2)
    require(aa == (1, 2), ("a", aa))
    ea = endpoint(0)
    eb = endpoint(2)
    ff = tuple((x+y) % 3 for x, y in zip(ea, eb))
    require(ea == (0,)*6 and ff == (0, 1, 1, 0, 2, 2), ("endpoint", ea, eb))
    a0, b0 = mat("010/000/000"), mat("000/121/000")
    baseline = decompose(a0, b0, (mat("222/020/000"), mat("020/000/000")))
    require(all(comm(x, y) == zero(3) for x, y in zip(*baseline)), "b constant")
    gap_rows()
    cb = decompose(GAP_A, GAP_B, GAP_K)
    gg = cycle(cb, 6, 0, 6)
    bb = tuple((f+g) % 3 for f, g in zip(ff, gg))
    require(gg == (1, 2, 0, 0, 2, 1) and bb == (1, 0, 1, 0, 1, 0),
            ("gap", gg, bb))
    print("PASS: complete matrix cycles; rows start at d=2.")
    print("F:", ff, "a:", aa, "gap:", gg, "b:", bb)


def direct_word_checks():
    # Evaluate explicit rational-word expansions, without the 8x8 matrices.
    table = cuts.small_bracket(5, 3)
    for d in range(2, 5):
        w = 3*d+2
        if d > 2:
            table = cuts.extend(table, w-3, False)
        f = a = g = 0
        for word in product((0, 1), repeat=w):
            if not word[0]:
                continue
            score = residue(Q(table[cuts.bits(word)], 18))
            if not score:
                continue
            i, *tail = cuts.span.decode(word)
            if tail and all(j % 3 == 0 for j in tail[1:]):
                j = tail[0]
                # Negative latest z/(1+z), then z^3/(1+z^3).
                t = (-1)**i * (-1)**(j//3-1) if j % 3 == 0 else 0
                # Positive latest z^2/(1+z), then z^2/(1+z^3).
                if i >= 2 and j % 3 == 2:
                    t += (-1)**(i-2+j//3)
                f += score*t*(-1)**(sum(tail[1:])//3)
            if i % 3 == 2 and all(j % 3 == 0 for j in tail):
                a += score*(-1)**d
            h, x, y, v = int(i == 2), int(i == 2), -int(i == 3), 0
            for j in tail:
                mult = 2*int(j == 1)+int(j == 2)
                v = (-1)**j*v+(x*(-1)**(j-3) if j >= 3 else 0)
                v += y*(-1)**(j-2) if j >= 2 else 0
                x, y = x*mult+h*int(j <= 2), y*mult-h*int(j in (2, 3))
                h *= mult
            g += score*v
        actual = f % 3, a % 3, g % 3
        require(actual == [(0, 1, 1), (1, 2, 2), (1, 1, 0)][d-2],
                ("literal words", d, actual))
        print("PASS: weight", w, 2**(w-1), "words with leading 1;", actual)


def jet_checks():
    # Independent original rational symbolic jets, evaluated modulo 3.
    first = cuts.small_bracket(5, 3)
    for w, table in ((8, first), (11, cuts.extend(first, 8, False))):
        def reader(word):
            return Q(table[cuts.bits(cuts.span.encode(word))], 18)

        polys = jets.generate(w, reader=reader, check_primitive=True)

        def polynomial_row(row, extra=()):
            out = [0]*(w//3+2)
            for mono, c in row.items():
                coefficient = residue(c)
                degree = 0
                for index in mono+extra:
                    k, r = divmod(index, 3)
                    degree += k
                    coefficient *= (1, -1, 0)[r]*comb(2*k, k)
                out[degree] = (out[degree]+coefficient) % 3
            return out

        f = polynomial_row(polys[0])
        a = [2*sum(items) % 3 for items in
             zip(*(polynomial_row(row, (i+3,)) for i, row in enumerate(polys[1:])))]
        b = [sum(items) % 3 for items in
             zip(f, *(polynomial_row(row) for row in polys[1:]))]
        require(all(row[0] == 0 for row in (f, a, b)), "constant term")
        require((f[1], a[1], b[1]) == ((0, 1, 1) if w == 8 else (1, 2, 0)),
                ("symbolic rows", w, f, a, b))
        print("PASS: original rational jets at weight", w, "F, a, b:", f, a, b)


def airy_check():
    # Compare h and S formulas coefficientwise to the original recurrence.
    h = v = Q(1)
    for j in range(61):
        if j:
            h *= Q((6*j-5)*(6*j-3)*(6*j-1), 24*j)
            v *= Q(2*(3*j)*(3*j-1)*(3*j-2), 6*j+1)
        require(residue(h) == (-1)**j*comb(2*j, j) % 3, ("h", j))
        require(residue(v) == int(j == 0), ("V", j))
        c = h
        for i in range(61):
            k, r = divmod(i, 3)
            # S_i = A X_i/A^i = (1,-1,0)[r] h'_k A^(1+2k).
            expect = Q((1, -1, 0)[r]*(-1)**j*comb(2*(k+j), k+j)*comb(k+j, j),
                       4**(k+j))
            require(residue(c) == residue(expect), ("S", j, i))
            c *= (3*j+Q(1, 2)+i)/(i+1)
    print("PASS: h, V and all S through degree and index 60.")


if __name__ == "__main__":
    airy_check()
    matrix_checks()
    direct_word_checks()
    jet_checks()
