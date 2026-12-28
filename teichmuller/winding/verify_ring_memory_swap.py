"""Independent swap tests: pair cuts, mixed differences and unrestricted filtration."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb

from verify_ring_clock_airy import column, det, differences, table
from verify_ring_edge_depth_finite import Transfer, require

PRIME = 1000003


def basis(rows, prime=PRIME):
    pivots = {}
    for row in rows:
        v = [x % prime for x in row]
        for i in range(len(v)):
            t = v[i]
            if not t:
                continue
            if i not in pivots:
                pivots[i] = [x*pow(t, -1, prime) % prime for x in v]
                break
            v = [(x-t*y) % prime for x, y in zip(v, pivots[i])]
    return list(pivots.values())


def blocks(r):
    return [sum(w, ()) for w in product(((2, 3), (3, 2)), repeat=r)]


def sign_certificate(values, degree, sign):
    d = differences(values)
    require(len(d) > degree and d[0]*sign > 0 and d[degree]*sign > 0, "degree endpoints")
    require(all(x*sign >= 0 for x in d) and not any(d[degree+1:]), "Newton signs")


def act(h, k, g):
    out = [0]*(len(g)+k-1)
    for j, c in enumerate(g):
        if c:
            for i, a in enumerate(column(h, k, j)):
                out[i] += c*a
    return out


def pair(h, j, difference):
    v = [0]*j+[1]
    u = act(h+3, 2, act(h, 3, v))
    if not difference:
        return u
    w = act(h+2, 3, act(h, 2, v))
    return [a-b for a, b in zip(u, w)]


def prefix_step(h):
    def row(c, i):
        return [sum(comb(k, i)*x for k, x in enumerate(pair(h, j, c))) for j in range(8)]
    return det([row(True, i) for i in range(5)] + [row(False, i) for i in range(3)])


def suffix_step(h):
    return det([pair(h, j, True)[:4] for j in range(3)] + [pair(h, 0, False)[:4]])


def induction():
    sign_certificate([suffix_step(23+5*i) for i in range(21)], 8, -1)
    sign_certificate([prefix_step(3+5*i) for i in range(41)], 10, 1)
    a = [det([row[:2] for row in table(3+5*i, 5, blocks(1))]) for i in range(11)]
    sign_certificate(a, 7, 1 if a[0] > 0 else -1)
    for r in (2, 3, 4, 5):
        dim = 24 if r == 5 else 2**r
        for h in range(1, 38):
            rows = [list(v[:dim]) for v in table(h, 5*r, blocks(r))]
            if r == 5:
                rows = [[a-b for a, b in zip(v, rows[0])] for v in rows[1:]]
            for v in rows:
                if h == 37:
                    require(v[0] % 37 == 0, "zero residue")
                    v[0] //= 37
                else:
                    v[0] *= pow(h, -1, 37)
            require(len(basis(rows, 37)) == dim, ("seed", r, h))
    print("PASS: three signed Newton certificates and all 37 residues for each prefix seed.")


def dot(row, vector):
    return sum(x*y for x, y in zip(row, vector))


def cuts():
    # Direct physical transfer, in the original p basis rather than t.
    for r, s in product(range(6), range(7)):
        n = 5*(r+s)+4
        t = Transfer(n)
        suffix = []
        for word in blocks(s):
            v, rem = None, 0
            for k in reversed(word+(2, 2)):
                v = t.backward(0, rem, k, v)
                rem += k
            suffix.append(v)
        m = min(3*s, 2**s) if s else 1
        require(len(basis(suffix)) == m, ("suffix", s))
        rows = []
        for word in blocks(r):
            v, rem = t.initial(), n
            for k in word:
                rem -= k
                v = t.forward(0, rem, k, v)
            rows.append([dot(v, u) for u in suffix])
        require(len(basis(rows)) == (min(2**r, 5*r, m) if r else 1), ("cut", r, s))
    print("PASS: 42 physical swap cut matrices, including all exceptional small edges.")


def mixed():
    # Build C/5 in theta from t=1/2-2*theta, including all degrees up to 7.
    h = 3
    modulus = 5
    matrix = []
    for j in range(5):
        row = [Q(0)]*5
        for i in range(j+1):
            c = comb(j, i)*Q(1, 4)**(j-i)*Q(-1, 2)**i
            for k, x in enumerate(pair(h, i, True)):
                for l in range(k+1):
                    a = c*x*comb(k, l)*Q(1, 2)**(k-l)*(-2)**l
                    row[l % 5] += a/(5*16**5)
        matrix.append([x.numerator*pow(x.denominator, -1, modulus) % modulus for x in row])
    require(matrix == [[0, 2, 0, 0, 0], [3, 3, 2, 0, 0], [0, 4, 1, 2, 0],
                       [0, 0, 0, 4, 2], [2, 0, 0, 3, 2]], "mixed matrix")
    v = [sum(row) % 5 for row in matrix]
    require(v[0] == 2 and all((dot(row, v)-3*a) % 5 == 0 for row, a in zip(matrix, v)),
            "left output relation")
    # Compare to raw differences on physical coefficients, not reduced modulo five.
    base = Transfer(104)
    p = base.backward(0, 2, 2, base.source(0, 2))
    for k in range(1, 21):
        n = 5*k+4
        x = base.backward(0, n-2, 2, base.backward(0, n-5, 3, p))
        y = base.backward(0, n-3, 3, base.backward(0, n-5, 2, p))
        p = tuple(a-b for a, b in zip(x, y))
        value = Q(dot([(-1)**j * (1 << (n-j)) for j in range(n)], p), 3*16**n*5**(k+1))
        require(value.numerator*pow(value.denominator, -1, 5) % 5 == pow(3, k-1, 5),
                ("mixed", k))
    print("PASS: quotient matrix, its exact relation, and physical differences through 20 swaps.")


def unrestricted():
    total = 0
    for w in range(5, 23):
        base = Transfer(w)

        @lru_cache(None)
        def rows(p, r):
            if r < 0 or p < 3*r:
                return []
            if p == 0:
                return [base.initial()]
            rem = w-p
            out = []
            for j in range(1, p+1):
                for v in rows(p-j, r):
                    out.append(base.forward(0, rem, j, v))
            if r:
                for i in range(1, p//2+1):
                    for j in range(i+1, p-i+1):
                        for v in rows(p-i-j, r-1):
                            x = base.forward(0, rem, j, base.forward(0, rem+j, i, v))
                            y = base.forward(0, rem, i, base.forward(0, rem+i, j, v))
                            out.append([a-b for a, b in zip(x, y)])
            return basis(out)

        @lru_cache(None)
        def tails(n):
            out = [base.source(0, n)]
            for k in range(1, n-1):
                for v in tails(n-k):
                    out.append(base.backward(0, n-k, k, v))
            return basis(out)

        maximum = 0
        for p in range(3, w-1):
            h = w-p-1
            for r in range(1, p//3+1):
                left = rows(p, r)
                low, high = max(0, 4*r-p), p-2*r
                require(len(left) == max(0, min(h, high)-low+1), ("derivatives", w, p, r))
                # The original coordinate p/V and b/V differ by a constant shift.
                require(all(not any(row[:low]) for row in left), "low terms")
                mat = [[dot(row, v) for v in tails(h+1)] for row in left]
                count = max(0, min(h-3, high)-low+1) + int(max(low, h-2) <= min(high, h))
                require(len(basis(mat)) == count, ("restricted suffix", w, p, r))
                total += 1
                if count:
                    maximum = max(maximum, r)
        require(maximum == (w-1)//4, ("first weight", w))
        rows.cache_clear()
        tails.cache_clear()
    print("PASS:", total, "unrestricted differential and physical suffix ranks through weight 22.")


if __name__ == "__main__":
    induction()
    cuts()
    mixed()
    unrestricted()
