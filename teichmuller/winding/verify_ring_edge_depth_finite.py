"""Exact high-depth tests for the fixed Airy generator; standard library.

Run with python -B verify_ring_edge_depth_finite.py [--depth 7].
The only upstream arithmetic is the small odd projection table; the
transfer, edge polynomial and binary commutators are generated here.
See ring-edge-depth-finite.md for the derivation and hypotheses.
"""
from argparse import ArgumentParser
from array import array
from fractions import Fraction as Q
from itertools import product
from math import comb
from operator import mul

import verify_ring_edge_span as span


def require(ok, context):
    if not ok:
        raise ArithmeticError(context)


def integer(x):
    require(x.denominator == 1, x)
    return x.numerator


def bits(word):
    return int("".join(map(str, word)), 2)


def lifted(n):
    # Integer multiples chosen to put both weight-12 brackets over 288.
    scale = {3: 1, 5: 18, 7: 16, 9: 288}[n]
    values = [integer(scale*span.projection(s)) for s in product((0, 1), repeat=n)]
    for j in range(1 << n):
        rev = int(format(j, f"0{n}b")[::-1], 2)
        require(values[j] == values[rev], ("primitive reversal", n, j))
    return values


def insert(left, right, m, k):
    # The right cut is done first. Insert the k-block at each seam.
    # Binary integer MSB first, boundary letters 0 and 1.
    out = [0]*(1 << (m+k))
    right_terms = [(j, c) for j, c in enumerate(right) if c]
    for mask, factor in enumerate(left):
        if not factor:
            continue
        for r in range(m+1):
            sign = ((mask >> (r-1)) & 1 if r else 1)-((mask >> r) & 1)
            if sign:
                gap = ((mask >> r) << (r+k)) | (mask & ((1 << r)-1))
                for j, c in right_terms:
                    out[gap | (j << r)] += factor*sign*c
    return out


def small_bracket(a, b):
    x, y = lifted(a), lifted(b)
    return [p-q for p, q in zip(insert(x, y, a, b), insert(y, x, b, a))]


def delta():
    c = [x-3*y for x, y in zip(small_bracket(3, 9), small_bracket(5, 7))]
    for s in product((0, 1), repeat=12):
        m = bits(s)
        require(sum(s) >= 4 or not c[m], ("depth below four", m))
        require(c[m] == -c[bits(s[::-1])], ("reversal", m))
        if s[0] and not s[-1]:
            x, y = span.scores(s)
            require(c[m] == 288*(x-3*y), ("Delta", m))
    require(c[bits(span.encode((4, 2, 4, 2)))] == 32*691, "Delta sign")
    return c


def extend(parent, m, last=False):
    # [parent, partial_3]. For each fixed slot the coefficient of a
    # length-three deletion depends on just five neighbouring bits.
    n = m+3
    table = lifted(3)
    five = [((t & 1)-(t >> 4))*table[(t >> 1) & 7] for t in range(32)]
    out = array("q", [0])*(1 << n)
    masks = [(r, (1 << r)-1) for r in range(m+1)]
    skip = (1 << m)-1
    start, step = (1 << (n-1), 2) if last else (0, 1)
    for x in range(start, 1 << n, step):
        marked = (x << 1) | 1
        total = 0
        for r, low in masks:
            c = five[(marked >> r) & 31]
            if c:
                total += c*parent[((x >> 3) & ~low) | (x & low)]
        for r in range(4):
            sign = ((marked >> r) & 1)-((marked >> (r+m+1)) & 1)
            if sign:
                low = (1 << r)-1
                factor = sign*table[((x >> m) & ~low) | (x & low)]
                if factor:
                    total -= factor*parent[(x >> r) & skip]
        out[x] = total
    return out


def convolve(a, b):
    n = len(a)
    return tuple(sum(a[i]*b[k-i] for i in range(k+1)) for k in range(n))


class Transfer:
    # Physical variable V=(1-q)^(-3/2), p=P_j-j. At parsed weight n,
    # branch delta, basis index l means p^l V^(n+delta-l).
    # Every transition of length k carries the artificial multiplier 8^k.
    def __init__(self, n):
        self.n = n
        self.h = [Q(comb(2*i, i), 4**i) for i in range(n+3)]
        jump = [integer(-i*self.h[i+1]*8**i) for i in range(n+1)]
        self.powers = [(1,)+(0,)*n]
        for _ in range(n):
            self.powers.append(convolve(self.powers[-1], jump))
        self.cache = {}

    def initial(self):
        return tuple((-1)**j*(1 << (self.n-j)) for j in range(self.n))

    def source(self, tag, k):
        # All sources scaled by 3*8^k to clear one possible factor of 3.
        require(k >= 2, "convergent first index")
        result = [0]*k
        for i in range(1, k+1):
            if tag == 0:
                c = -self.h[i-1]/((2*i-3)*i)
            elif tag == 1:
                c = (i-1)*self.h[i+1]/2
            else:
                c = Q(i-1)
            result[k-i] = integer(3*8**k*c*(-1)**(k-i)*comb(k-1, i-1))
        return tuple(result)

    def matrix(self, tag, r, k):
        # Columns of U_k on the input polynomials of processed weight r.
        key = tag, r, k
        if key in self.cache:
            return self.cache[key]
        delta = (Q(-1), Q(1), Q(4, 3))[tag]
        columns = []
        for l in range(r):
            exponent = (r+delta-l)*3/2
            ordinary = [1]
            for j in range(1, k+1):
                ordinary.append(integer((exponent+j-1)*8*ordinary[-1]/j))
            col = [0]*(r+k)
            for d in range(min(l, k)+1):
                g = self.powers[d]
                for j in range(max(d, 1), k+1):
                    value = sum(g[i]*ordinary[j-i] for i in range(d, j+1))
                    col[l-d+k-j] += (value*comb(l, d)*comb(k-1, j-1)*(-8)**(k-j))
            columns.append(tuple(col))
        self.cache[key] = tuple(columns)
        return self.cache[key]

    def backward(self, tag, r, k, vector):
        if not r:
            return self.source(tag, k)
        columns = self.matrix(tag, r, k)
        return tuple(sum(map(mul, row, vector)) for row in zip(*columns))

    def forward(self, tag, r, k, functional):
        return tuple(sum(map(mul, col, functional)) for col in self.matrix(tag, r, k))

    def project(self, values, tag):
        n = self.n
        middle = n//2
        # Group by the block 10^(k-1) containing bit middle (zero-based).
        # There are few distinct prefixes and suffixes even for a long word.
        left = [{0: self.initial()}]
        for l in range(1, middle+1):
            table = {}
            for k in range(1, l+1):
                for bits, vector in left[l-k].items():
                    table[(bits << k) | (1 << (k-1))] = self.forward(tag, n-l, k, vector)
            left.append(table)
        right = [{0: ()}, {}]
        for r in range(2, n-middle):
            table = {}
            for k in range(1, r+1):
                for bits, vector in right[r-k].items():
                    table[(1 << (r-1)) | bits] = self.backward(tag, r-k, k, vector)
            right.append(table)
        result = 0
        for l, prefixes in enumerate(left):
            for r, suffixes in enumerate(right):
                k = n-l-r
                if not suffixes or (r == 0 and k < 2):
                    continue
                cols = [(bits, self.backward(tag, r, k, vector))
                        for bits, vector in suffixes.items()]
                for bits, vector in prefixes.items():
                    mask = (bits << (n-l)) | (1 << (n-l-1))
                    # Sum by the detector before applying the prefix.
                    combined = [0]*(n-l)
                    for suffix, column in cols:
                        c = values[mask | suffix]
                        if c:
                            for j, a in enumerate(column):
                                combined[j] += c*a
                    result += sum(map(mul, vector, combined))
        return Q(result, 288*3*16**n)


def readings(n, values):
    t = Transfer(n)
    c, f, g = (t.project(values, j) for j in range(3))
    z = Q(2, 3)
    a = -2*z**n*f+z**(n-1)*c/2
    b = z**n*g-Q(4, 3)*z**(n-1)*c
    return (c, a, b)

EXPECTED = {
    12: (Q(581083303725, 262144), Q(2296026507005, 1889568),
         -Q(103590178730725, 17006112)),
    15: (Q(109982251729868205, 33554432), Q(1413288621844938625, 2902376448),
         -Q(191181501223497841135, 66119763456)),
    18: (Q(1383489684052353628245, 134217728), Q(122400309313995537955, 136048896),
         -Q(1562503024988695265216815, 297538935552)),
    21: (Q(3616057013929133552237016495, 68719476736),
         Q(8563551720106136302322605825, 5642219814912),
         -Q(4988127426151426979149080819565, 514147280633856)),
    24: (Q(7567737619919359690611756948645, 17179869184),
         Q(528881463322367676255882647185, 99179645184),
         -Q(5011793262053340106444315518668945, 144603922678272)),
}


def word_check():
    import generate_ring_edge_zeta as sparse
    import generate_ring_edge_powers as powers
    rows, positions, steps = sparse.generate(8, return_trajectory=True)
    gap = powers.gap_sources(positions, steps, 7)
    checks = 0
    for n in range(2, 10):
        t = Transfer(n)
        for s in span.admissible(n):
            word = span.decode(s)
            f, g = Q(0), Q(0)
            for p in range(n-1):
                value = gap[n-2, p].get(word, 0)
                f += t.h[p+3]*value/2
                g += value
            for tag, expected in enumerate((rows[n-1].get(word, 0), f, g)):
                r = word[0]
                vector = t.source(tag, r)
                for k in word[1:]:
                    vector = t.backward(tag, r, k, vector)
                    r += k
                actual = Q(sum(map(mul, vector, t.initial())), 3*16**n)
                require(actual == expected, ("word check", word, tag, actual, expected))
                checks += 1
    print(f"PASS: {checks} top-weight word checks against original generators.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, choices=range(4, 9), default=7)
    args = parser.parse_args()
    word_check()
    detector = delta()
    for d in range(4, args.depth+1):
        n = 3*d
        if d > 4:
            detector = extend(detector, n-3, d == args.depth)
        first = 1 << (n-1)
        counts = [0]*(n+1)
        for i in range(first, 2*first, 2):
            if detector[i]:
                counts[i.bit_count()] += 1
        require(not any(counts[:d]) and counts[d] > 0, ("depth check", n, counts))
        values = readings(n, detector)
        require(values == EXPECTED[n] and all(values), ("readings", n, values))
        print(f"depth {d}, weight {n}, nonzero on {sum(counts)} admissible words; "
              f"{counts[d]} at depth {d}.")
        print("C, a, b:", *map(str, values), flush=True)
    print("PASS: exact finite cuts; no period injectivity test.")


if __name__ == "__main__":
    main()
