"""Exact 42-choose-37 row-erasure certificate for fourteen.md (standard library).
Run python -B kempe/cognates/fourteen.py.  No outputs are written to disk.
"""
from fractions import Fraction
from itertools import combinations
from math import comb, factorial

if __package__:
    from . import finite
    from .shared_stroke import COLUMNS, flipped, max_row_sum, scalar_count
else:
    import finite
    from shared_stroke import COLUMNS, flipped, max_row_sum, scalar_count


def pair_counts():
    """Lower bounds for the independent rows from each pair of settings."""
    for a, b in combinations(finite.FLIPS, 2):
        same = [c for c in COLUMNS if flipped(c, a) == flipped(c, b)]
        changed = [c for c in COLUMNS if c not in same]
        counts = (scalar_count(changed), 1+scalar_count(same))
        assert min(counts) >= 14
        if (a, b) == (0, 6):
            assert len(changed) == counts[0] == 14
        print("Settings", a, b, ": changed / unchanged incl. constant", counts)


def coefficients():
    """Return row IDs and rational approximations to the 5 x 37 coefficient block."""
    basis = [(s, t) for s in finite.FLIPS for t in finite.BASE_POINTS if s == 0 or t != 53]
    extra = [(6, 53), (11, 53)] + [(s, 50) for s in finite.FLIPS]
    assert len(basis) == 37 and len(set(basis+extra)) == 42
    previous = finite.SCALE
    try:
        finite.SCALE = 10**62
        matrix = [finite.row(s, t) for s, t in basis]
        more = [finite.row(s, t) for s, t in extra]
    finally:
        finite.SCALE = previous
    c, d = finite.inverse_numerator(matrix)
    delta = Fraction(72*max_row_sum(c), abs(d))
    assert delta < 1
    r = [[Fraction(sum(a*b for a, b in zip(v, cc)), d) for cc in zip(*c)] for v in more]
    eta = (1+max_row_sum(r))*delta/(1-delta)
    return basis+extra, r, eta


def min_minor(columns):
    """Minimum absolute 5x5 minor by exact Laplace expansion, reusing prefixes."""
    n = len(columns)
    assert n == 42 and all(len(c) == 5 for c in columns)
    total = 0
    answer = indexes = None
    steps = {}
    for size in (3, 4):
        rows = list(combinations(range(5), size-1))
        # Signs and row subsets for expansion along the newest (last) column.
        steps[size] = [[(rows.index(rs[:i]+rs[i+1:]), col, (-1)**(size-1-i))
                        for i, col in enumerate(rs)]
                       for rs in combinations(range(5), size)]
    for a in range(n-4):
        u = columns[a]
        for b in range(a+1, n-3):
            v = columns[b]
            pairs = [u[i]*v[j]-u[j]*v[i] for i, j in combinations(range(5), 2)]
            for c in range(b+1, n-2):
                t = columns[c]
                triples = [sum(pairs[i]*t[j]*s for i, j, s in rules) for rules in steps[3]]
                for d in range(c+1, n-1):
                    g = columns[d]
                    # Lexicographic row subsets omit rows 4,3,2,1,0 in that order.
                    m4, m3, m2, m1, m0 = [
                        sum(triples[i]*g[j]*s for i, j, s in rules) for rules in steps[4]]
                    for e in range(d+1, n):
                        h = columns[e]
                        val = abs(m4*h[4]-m3*h[3]+m2*h[2]-m1*h[1]+m0*h[0])
                        total += 1
                        if answer is None or val < answer:
                            answer, indexes = val, (a, b, c, d, e)
    assert total == comb(n, 5) == 850668
    return answer, indexes


def direct_check(columns):
    """Separate permutation expansion for the extremal minor."""
    from itertools import permutations
    from math import prod
    value = 0
    for p in permutations(range(5)):
        swaps = sum(p[i] > p[j] for i, j in combinations(range(5), 2))
        value += (-1)**swaps*prod(columns[i][p[i]] for i in range(5))
    return abs(value)


def verify():
    pair_counts()
    ids, r, eta = coefficients()
    q = 10**39
    # Exact dual is [-X | I_5]. Flipping individual column signs does not
    # affect absolute minors, so use positive approximations to X instead.
    data = [[round(t*q) for t in line]+[q*int(i == j) for j in range(5)]
            for i, line in enumerate(r)]
    columns = list(zip(*data))
    maximum = Fraction(max(max(map(abs, line)) for line in data), q)
    epsilon = eta+Fraction(1, 2*q)
    error = 5*factorial(5)*epsilon*(maximum+epsilon)**4
    value, indexes = min_minor(columns)
    assert direct_check([columns[i] for i in indexes]) == value
    minimum = Fraction(value, q**5)
    assert eta < Fraction(11, 10**53) and maximum < Fraction(108, 100)
    assert error < Fraction(41, 10**38) < Fraction(11, 10**24) < minimum
    print("Exact rational comparisons passed. Rounded values:")
    print("max entry=%.10g; eta=%.10g; determinant error <= %.10g" % (maximum, eta, error))
    print("smallest absolute rounded minor=%.10g; removed rows" % minimum,
          [ids[i] for i in indexes])
    print("PASS: 850668 choices of 5 omitted rows; all remaining 37 rows independent.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use normal Python without -O.")
    verify()
