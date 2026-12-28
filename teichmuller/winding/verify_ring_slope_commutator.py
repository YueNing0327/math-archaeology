"""Exact certificates for ring-slope-commutator.md.

Compute the four small generator matrices from the odd primitive tables.
Cross-check first brackets with all binary words using independent insertions
and two different word expansions of the cubic response.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod

import verify_ring_edge_depth_finite as finite
import verify_ring_edge_span as odd
from verify_ring_depth_matrix import (
    a, b, add, comm, constant, entry, identity, mul, scale, zero,
)

TABLE = {
    3: (Q(2), Q(4), Q(-1)),
    5: (Q(6), Q(19), Q(-10)),
    7: (Q(18), Q(493, 8), Q(-145, 4)),
    9: (Q(170, 3), Q(13921, 72), Q(-8023, 72)),
}
ZERO = zero, zero


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def generator(n):
    field = ZERO
    for w in product((0, 1), repeat=n):
        # Chronological positive-form word, then reversed and signed.
        require(odd.projection(w) == odd.projection(w[::-1]), ("reversal", w))
        matrix = identity
        for digit in reversed(w):
            matrix = mul(matrix, b if digit else a)
        field = add(field, scale(matrix, (-1)**sum(w)*odd.projection(w)))
    h, u, v = TABLE[n]
    expected = (constant(h, 2, u, -h, -h, -(u+h)/2, 0, 0, 0),
                constant(1, 0, v, -h, -1, -(u+v+1)/2, 0, 0, 0))
    require(field == expected, ("field", n, field))
    right = (constant(h, 2, 0, 0, h, 0, 0, 0, h),
             constant(1, 0, 0, 0, -1, 0, 0, 0, -1))
    left = add(field, scale(right, -1))
    require(comm(right, a) == comm(left, b) == ZERO, ("inner derivation", n))
    return left, right


def expected_response(indices):
    c = -Q(691, 9)*prod(TABLE[r][0] for r in indices)
    return c, -c*(Q(3, 2)+sum(1/TABLE[r][0] for r in indices))


def matrix_checks():
    generators = {n: generator(n) for n in TABLE}
    for (left, right), (other, second) in product(generators.values(), repeat=2):
        require(comm(right, second) == ZERO, "commuting right multipliers")
        for row in comm(left, other):
            require(not any(row[j] for j in (0, 1, 3, 4, 6, 7, 8)), "column support")
    m3, m5, m7, m9 = (generators[r][0] for r in TABLE)
    delta = add(comm(m9, m3), scale(comm(m7, m5), -3))
    chains = [(3,)*j for j in range(31)]
    chains += [(3,)*j+(5,) for j in range(30)]
    chains += list(product(TABLE, repeat=3))
    for indices in chains:
        col = delta
        for r in indices:
            col = comm(generators[r][0], col)
        require(entry(col) == expected_response(indices), ("chain", indices))
    print("PASS:", sum(2**n for n in TABLE), "regularized words,",
          len(chains), "nested matrix chains.")


def word_checks():
    base = finite.delta()
    for indices in [(), (3,), (5,)]:
        n, table, factor = 12, base, 288
        for r in indices:
            little = finite.lifted(r)
            table = [x-y for x, y in zip(finite.insert(table, little, n, r),
                                         finite.insert(little, table, r, n))]
            factor *= {3: 1, 5: 18}[r]
            n += r
        require(all(not x or j.bit_count() >= 4+len(indices)
                    for j, x in enumerate(table)), ("depth", indices))
        linear = derivative = direct = 0
        for w in odd.admissible(n):
            score = table[finite.bits(w)]
            if not score:
                continue
            k, *tail = odd.decode(w)
            g, dg = k-1, -(k-1)*(k-2)//2
            for j in tail:
                g, dg = g*(j+1), dg*(j+1)-g*(j*(j-1)//2)
            linear += score*g
            derivative += score*dg
            # Direct coefficient of twice the infinitesimal cubic variation.
            twice = -(k+1)*prod(j+1 for j in tail)
            twice += 2*(2*tail[0]+1)*prod(j+1 for j in tail[1:]) if tail else 6
            direct += score*twice
        require(direct == derivative, ("cubic variation", n))
        pair = Q(linear, factor), Q(derivative, factor)
        require(pair == expected_response(indices), ("word reading", n, pair))
        print("Weight", n, ":", 2**(n-2), "admissible words; G, G'/2 =",
              str(pair[0]), str(pair[1]/2))


def congruence_checks():
    def residue(x):
        return x.numerator*pow(x.denominator, -1, 7) % 7

    for d in range(4, 47):
        g, dg = expected_response((3,)*(d-4))
        require(dg/2 == Q(691*2**(d-4)*(d-1), 36), ("D", d))
        require(residue(g) and bool(residue(dg)) == (d % 7 != 1), ("D mod 7", d))
        if d >= 5:
            h, dh = expected_response((3,)*(d-5)+(5,))
            require(dh/2 == Q(691*2**(d-5)*(3*d-5), 18), ("E", d))
            require(residue(h) and (residue(dh) or residue(dg)), ("E mod 7", d))
    print("PASS: mod 7 alternatives (depths 4 to 46).")


if __name__ == "__main__":
    matrix_checks()
    word_checks()
    congruence_checks()
