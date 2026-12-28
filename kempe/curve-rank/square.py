"""Exact certificates for square.md. Run with Python 3.10+, without -O."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product as pairs_of
from math import isqrt


def linear(*terms):
    size = max(len(v) for k, v in terms)
    return [sum(k*v[i] for k, v in terms if i < len(v)) for i in range(size)]


def product(*factors):
    p = [1]
    for f in factors:
        out = [0]*(len(p)+len(f)-1)
        for i, a in enumerate(p):
            for j, b in enumerate(f):
                out[i+j] += a*b
        p = out
    return p


def sym(a, b):
    assert len(a) == len(b)
    return [Q(x*v+y*u, 2) for x, y in zip(a, b) for u, v in zip(a, b)]


def read(h):
    n = isqrt(len(h))
    assert n*n == len(h)
    return [sum(val for k, val in enumerate(h) if k//n+k%n == j)
            for j in range(2*n-1)]


def inner(a, b, scale=1):
    # For rational coefficient calculations in x = sqrt(scale)*t.
    n = isqrt(len(a))
    assert n*n == len(a) == len(b)
    return sum(x*y*scale**(k//n+k%n) for k, (x, y) in enumerate(zip(a, b)))


def sextic():
    # Substitute t=x/sqrt(3) so all four real roots are rational.
    roots = [3, -1, -3, 1]
    factor = [3, 0, 1]
    H = []
    for r in roots:
        red = product(factor, [-r, 1])
        blue = product(*([-s, 1] for s in roots if s != r))
        K = linear((Q(1, 27), sym(red, blue)))
        assert read(K) == [1, 0, -Q(7, 9), 0, -Q(7, 27), 0, Q(1, 27)]
        H.append(K)
    assert linear((1, H[0]), (1, H[1])) == linear((1, H[2]), (1, H[3]))
    a, b = (linear((1, H[i]), (-1, H[i+1])) for i in (0, 2))
    assert inner(a, b, 3) == 0
    for i, j in combinations(range(4), 2):
        delta = linear((1, H[i]), (-1, H[j]))
        assert inner(delta, delta, 3) == Q(128 if i//2 == j//2 else 64, 3)
    print("Sextic: all 4 points; side^2 = 64/3, diagonal^2 = 128/3.")


def real_sextic_patterns():
    # Put root 0 in red. Each grouping is an edge among the other five roots.
    counts = [0, 0, 0]
    for edges in combinations(combinations(range(1, 6), 2), 4):
        rows = [tuple(r == 0 or r in e for e in edges) for r in range(6)]
        separated = [[i for i in range(4) if a[i] != b[i]]
                     for a, b in combinations(rows, 2)]
        if any(len(s) == 1 for s in separated):
            counts[0] += 1
        elif len(set(rows)) < 6:  # A common same-color pair.
            counts[1] += 1
        else:
            # All remaining patterns force equal signs on adjacent edges.
            forced = [s for s in separated if len(s) == 2
                      and set(edges[s[0]]) & set(edges[s[1]])]
            for plus in combinations(range(4), 2):
                assert any((i in plus) != (j in plus) for i, j in forced)
            counts[2] += 1
    assert sum(counts) == 210
    print("All-real sextic: 210 candidates (single support, common pair, cycle):",
          counts)


def balanced_patterns(d):
    """Independent of the weight-3 case split or the balancing formula.

    Place one root at 0000. A word with one 1 already fails the single-
    support test against that root; enumerate all remaining multisets.
    """
    words = [x for x in range(16) if x.bit_count() != 1]
    pairs = list(combinations(words, 2))
    one_bit = [(x, y) for x, y in pairs if (x ^ y).bit_count() == 1]
    surviving = []
    for other in combinations_with_replacement(words, 2*d-1):
        rows = (0,)+other
        if any(x in rows and y in rows for x, y in one_bit):
            continue
        columns = [tuple((x >> i) & 1 for x in rows) for i in range(4)]
        if any(sum(col) != d for col in columns) or len(set(columns)) < 4:
            continue
        if passes_degree_test(rows):
            surviving.append(rows)
    return surviving


def passes_degree_test(rows):
    for i, j in pairs_of((0, 1), (2, 3)):
        mask = (1 << i) | (1 << j)
        differing = [((r >> i) ^ (r >> j)) & 1 for r in rows]
        for x in set(rows):
            y = x ^ mask
            if y not in rows:
                continue
            side = ((x >> i) ^ (x >> j)) & 1
            # Degree of the ratio on the other side is half its root count.
            if 2*(rows.count(x)+rows.count(y)) > differing.count(1-side):
                return False
    return True


def eight_and_ten():
    even = tuple(i for i in range(16) if i.bit_count() % 2 == 0)
    assert balanced_patterns(4) == [even]
    assert balanced_patterns(5) == []
    # Construct involutions directly from their paired fibers. On one side
    # the remaining two bits agree, on the other side the two chosen bits do.
    maps = []
    for mask in (0b1010, 0b1001):
        for side in (0, 1):
            table = {}
            for x in even:
                submask = mask if (x & mask).bit_count() % 2 == side else mask ^ 15
                partner, = [y for y in even if y != x and not ((x ^ y) & submask)]
                table[x] = partner
            assert all(table[table[x]] == x for x in even)
            maps.append(table)
    # No circular order on these eight labels preserves adjacency under
    # the four maps. Check all 7! orders starting at 0000, without assuming
    # the group calculation used in the proof.
    for tail in permutations(even[1:]):
        order = (0,)+tail
        edges = {frozenset((x, order[i-1])) for i, x in enumerate(order)}
        assert any(frozenset((T[x], T[y])) not in edges
                   for T in maps for x, y in edges)
    print("Degrees 8,10: 1 and 0 surviving code multisets; 5040 circular orders excluded.")


def all_real_square():
    X, Y = [-1, -3, 1], [0, -1, 2]
    h = [product(*([X]*(3-i)+[Y]*i)) for i in range(4)]

    def block(i, j):
        return sym(h[i], h[j])

    E = linear((2, block(0, 2)), (-2, block(1, 1)))
    F = linear((2, block(1, 3)), (-2, block(2, 2)))
    a, b, c = inner(E, E), inner(F, F), inner(E, F)
    assert (a, b, c) == (656892, 72708, -5124)
    S, P = -2*a/c, a/b
    assert (S, P) == (Q(109482, 427), Q(54741, 6059))

    # Roots of s^2-S*s+P lie in (0,1/4) and (169,infinity).
    def equation(s):
        return s*s-S*s+P

    assert equation(0) > 0 > equation(Q(1, 4)) and equation(169) < 0
    assert X[1]**2-4*X[0]*X[2] == 13
    assert 2*X[1]*Y[1]-4*(X[0]*Y[2]+X[2]*Y[0]) == 14
    assert Y[1]**2-4*Y[0]*Y[2] == 1
    assert X[0] and 4*X[0]+2*X[1]+X[2]  # X at the two roots of Y.

    # Exact polynomial matrix K(r) modulo r^4-S*r^2+P.
    red = [h[1], linear((-1, h[2]))]
    blue = [linear((1, h[0]), (-S, h[2])), linear((1, h[1]), (-S, h[3])),
            h[2], h[3]]
    coeff = [linear(*[(1, sym(x, y)) for i, x in enumerate(red)
                      for j, y in enumerate(blue) if i+j == k]) for k in range(5)]
    coeff[0] = linear((1, coeff[0]), (-P, coeff[4]))
    coeff[2] = linear((1, coeff[2]), (S, coeff[4]))
    center = linear((1, block(0, 1)), (-S, block(1, 2)), (P, block(2, 3)))
    assert coeff[:4] == [center, linear((-Q(1, 2), E), (-S/2, F)),
                        [0]*49, linear((Q(1, 2), F))]
    target = product(X, Y, linear((1, product(X, X, X, X)),
                                  (-S, product(X, X, Y, Y)), (P, product(Y, Y, Y, Y))))
    assert read(center) == target and not any(read(E)) and not any(read(F))
    assert a+c*S+b*P == a-b*P == 0
    side2 = (a*S+2*c*P)/2
    assert side2 == Q(217755355943880, 2587193)
    print("12 real roots: Gram =", (a, b, c), "side^2 =", side2)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    sextic()
    real_sextic_patterns()
    eight_and_ten()
    all_real_square()
