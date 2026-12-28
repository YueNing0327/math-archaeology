"""Finite rational checks for ring-depth-prime.md and ring-depth-growth.md.

The proof for infinitely many primes and the large-order estimates are in
the manuscripts. No reduction of real periods is inferred from this script.
Standard library only; checks also run with Python -O.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, factorial, prod

import generate_ring_edge_powers as powers
import generate_ring_edge_zeta as sparse
import verify_ring_edge_span as span


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def projection_tables():
    table = {
        3: (0, 1, -2, 1, 1, -2, 1, 0),
        5: (0, 2, -8, 4, 12, -11, -1, 4, -8, 9, 4, -11, -1, 9, -6, 2,
            2, -6, 9, -1, -11, 4, 9, -8, 4, -1, -11, 12, 4, -8, 2, 0),
    }
    for s in (3, 5):
        scale = 1 if s == 3 else 2
        actual = tuple(scale*span.projection(word)
                       for word in product((0, 1), repeat=s))
        require(actual == table[s], ("primitive coefficients", s))
        for j in range(s):
            word = (0,)*j+(1,)+(0,)*(s-1-j)
            require(span.projection(word) == (-1)**j*comb(s-1, j), ("binomial", s, j))
        for u in range(1, s):
            word = (1,)*u+(0,)*(s-u)
            require(span.projection(word) == span.projection(word[::-1]),
                    ("reverse", s, u))


@cache
def cuts(word, order):
    """Apply cuts in the chronological order shown, not in operator order."""
    if not order:
        return Q(int(not word))
    return sum((factor*cuts(remnant, order[1:])
                for remnant, factor in span.derivative(word, order[0])), Q(0))


def order_for(m, k):
    return (3,)*k+(5,)+(3,)*(m-k)


def detector(word, m):
    return sum((-1)**k*comb(m, k)*cuts(word, order_for(m, k)) for k in range(m+1))


def temporal(indices):
    """Temporal indices start at the smallest summation index."""
    return span.encode(indices[::-1])


def special_word_checks():
    for m in range(1, 14):
        p, w = 2*m+5, 3*m+5
        isolated = temporal((1,)*(m-1)+(p-1, 2))
        require(isolated == (1,)*m+(0,)*(p-2)+(1, 0), ("order", m))
        for k in range(m+1):
            order = order_for(m, k)
            require(cuts(isolated, order) == (-1)**m*sum(s-1 for s in order[:-1]),
                    ("isolated 1", m, k))
        require(detector(isolated, m) == -2, ("isolated bracket", m))
        for d in range(1, w):
            require(detector((1,)*d+(0,)*(w-d), m) == 0, ("height one", m, d))
        inserted = sum(detector(temporal((1,)*k+(2,)+(1,)*(m-k-1)+(p-1,)), m)
                       for k in range(m))
        require(inserted == 2, ("sum over insertions", m))
    print("PASS: m=1..13; cut orders, isolated 1, every height-one word, insertions.")


def coefficient_rows(w):
    """Direct jet evaluation using harmonic products, without factorial ratios.

    All row keys use the generators' descending convention. Replacing H by
    H^n via strict stuffles offers a check on every multinomial coefficient.
    """
    r = w-1
    linear, source = Counter(), Counter()
    harmonic_power = {(): 1}
    for n in range(r):
        ell = r-n
        for indices, count in harmonic_power.items():
            if ell >= 2:
                linear[(2, ell-1)+indices] += (ell-1)*comb(r, ell)*count
            linear[(ell+1,)+indices] -= Q(comb(r, ell)*count, ell+1)
            source[(ell+1,)+indices] += ell*comb(w+1, ell+2)*count
        if n+1 < r:
            next_power = Counter()
            for indices, count in harmonic_power.items():
                for output, mult in sparse.stuffle(indices, (1,)):
                    next_power[output] += mult*count
            harmonic_power = next_power
    return linear, source


def residue(value, prime):
    value = Q(value)
    require(value.denominator % prime != 0, ("nonunit denominator", value, prime))
    return value.numerator*pow(value.denominator, -1, prime) % prime


def exhaustive():
    expected = {1: (156, -1866), 2: (-30085, 674388),
                3: (13678262, -456341340), 4: (-12308575280, 611287847424)}
    for m in range(1, 5):
        p, w = 2*m+5, 3*m+5
        linear, source = coefficient_rows(w)
        first = second = Q(0)
        for word in span.admissible(w):
            indices = span.decode(word)
            b = indices[0]
            common = Q(factorial(w-1), prod(factorial(t) for t in indices))
            jump = 0
            if b == 2 and len(indices) >= 2:
                jump = Q(2*indices[1], indices[1]+1)
            # Collate (7) and (8) independently, this time by a single word.
            require(linear[indices] == common*(jump-1), ("linear", indices))
            require(source[indices] == common*Q(w*(w+1)*(b-1), b+1), ("source", indices))
            value = detector(word, m)
            require((2*value).denominator == 1, ("cut denominator", indices))
            if not value:
                continue
            require(len(indices) >= m+1, ("depth", indices))
            a, g = value*linear[indices], value*source[indices]
            if p in (7, 11, 13):
                if residue(a, p):
                    require(indices == (2, p-1)+(1,)*(m-1), ("linear survivor", indices))
                if residue(g, p):
                    require(b == p-1 and sorted(indices[1:]) == [1]*(m-1)+[2],
                            ("source survivor", indices))
            first += a
            second += g
        require((first, second) == expected[m], ("full rows", m, first, second))
        print(f"m={m}: {2**(w-2)} words, lambda={first}, gamma={second}", end="")
        if p in (7, 11, 13):
            pair = residue(first, p), residue(second, p)
            require(pair == (2*factorial(m-1) % p, -2*factorial(m+1) % p),
                    ("mod prime", p, pair))
            print(f", mod {p}: {pair}")
        else:
            print(", composite control")
        cuts.cache_clear()
        span.derivative.cache_clear()
        sparse.stuffle.cache_clear()


def generator_signs():
    rows = sparse.generate(7)
    a, b = powers.generate(8, check=True)

    def act(row):
        return sum(v*detector(span.encode(word), 1)
                   for word, v in row.items() if sum(word) == 8)

    require((act(rows[7]), act(a[8]), act(b[8])) ==
            (Q(79605, 512), Q(399850, 2187), -Q(5206345, 6561)), "weight-8 cut order")
    print("PASS: original weight-8 generator signs before any limiting estimate.")


def growth_checks():
    # Check the binomial majorant and the rational leading ratio of the
    # fractional response to the kernel. These are finite arithmetic tests.
    h, v = [Q(1)], [Q(1)]
    for j in range(1, 65):
        h.append(h[-1]*Q((6*j-5)*(6*j-3)*(6*j-1), 24*j))
        v.append(v[-1]*Q(4*(3*j)*(3*j-1)*(3*j-2), 12*j+2))
        for i in range(j+1):
            require(h[i]*h[j-i]*comb(j, i)**2 <= h[j], ("convolution", i, j))
        ratio = v[j]*h[j-1]/(v[j-1]*h[j])
        require(abs(ratio-1-Q(1, 3*j)) <= Q(3, j*j), ("fractional kernel", j))
    print("PASS: convolution and kernel checks through index 64.")


if __name__ == "__main__":
    projection_tables()
    special_word_checks()
    exhaustive()
    generator_signs()
    growth_checks()
