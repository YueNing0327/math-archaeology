"""Universal shared-stroke proof + exact check for the 39 specified poses.
Run python -B kempe/cognates/shared_stroke.py. No packages required.
Arm numbers 1..9; A,B,C are the lower and D,E,F the upper stroke limits.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations

if __package__:
    from .finite import BASE_POINTS, FLIPS, inverse_numerator, row
else:
    from finite import BASE_POINTS, FLIPS, inverse_numerator, row

# Face selectors in the order in shared-stroke.md. Empty label means rational.
SELECTORS = [("", "C"), ("ABDF", "C"), ("ABDE", "C"), ("BC", "D"),
             ("", "F"), ("ACEF", "C"), ("DE", "B"), ("ACDE", "E"),
             ("BC", "B"), ("ABDF", "B"), ("BCDE", "D"), ("", None)]
WITNESS = [(26, 35), (15, 56), (36, 45), (68, 89), (48, 57), (18, 46),
           (19, 38), (39, 78), (67, 79), (28, 49), (16, 29), (58, 69)]
ARMS = {i+1: "ABC"[i//3]+"DEF"[i%3] for i in range(9)}
COLUMNS = {10*i+j: ARMS[i]+ARMS[j] for i, j in combinations(ARMS, 2)}


def flipped(column, setting):
    i, j = divmod(column, 10)
    return (i-1 in FLIPS[setting]) != (j-1 in FLIPS[setting])


def label(*columns):
    counts = Counter(''.join(COLUMNS[c] for c in columns))
    return ''.join(sorted(z for z in counts if counts[z] % 2))


def survives(columns, selector):
    odd, zero = selector
    return label(*columns) == odd and (
        zero is None or sum(COLUMNS[c].count(zero) for c in columns) < 2)


def scalar_count(columns):
    groups = Counter(label(c) for c in columns)
    return sum(min(n, 3-len(g)//2) for g, n in groups.items())


def universal():
    """Verify the finite parts of the proof, without choosing numerical lengths."""
    assert FLIPS[0] == ()
    classes = {c: (flipped(c, 6), flipped(c, 11)) for c in COLUMNS}
    active = [c for c in COLUMNS if any(classes[c])]
    fixed = [c for c in COLUMNS if c not in active]
    assert len(fixed) == scalar_count(fixed) == 11
    assert len({label(c) for c in fixed}) == 11 and all(label(c) for c in fixed)
    assert len(active) == 25
    assert [c for c in COLUMNS if survives([c], ("AB", "D"))] == [25, 36]

    options = [[(a, b) for a, b in combinations(active, 2)
                if classes[a] != classes[b] and survives([a, b], selector)]
               for selector in SELECTORS]
    # With 25 removed each selector forces one pair in table order.
    taken = {25}
    for candidates, assignment in zip(options, WITNESS):
        assert [pair for pair in candidates if taken.isdisjoint(pair)] == [assignment]
        taken.update(assignment)
    assert taken == set(active)
    # With 36 removed instead, six forced steps leave selector 5 empty.
    taken = {36}
    for index, pair in [(1, (26, 35)), (3, (16, 56)), (2, (25, 46)),
                        (4, (68, 89)), (6, (15, 67)), (9, (57, 78))]:
        assert [p for p in options[index-1] if taken.isdisjoint(p)] == [pair]
        taken.update(pair)
    assert not any(taken.isdisjoint(p) for p in options[4])
    print("Symbolic certificate: 11 invariant columns + intercept; "
          "25: twelve forced pairs; 36: conflict in slot 5.")
    for a, b in combinations((0, 6, 11), 2):
        same = [c for c in COLUMNS if flipped(c, a) == flipped(c, b)]
        different = [c for c in COLUMNS if c not in same]
        sizes = (scalar_count(different), 1+scalar_count(same))
        assert min(sizes) >= 13
        print(f"{a}, {b}: independent changed / unchanged incl. intercept: {sizes}")


def max_row_sum(matrix):
    return max(sum(map(abs, r)) for r in matrix)


def robust_numerical():
    """Certify all 741 minors via one integer inverse and a two-row extension."""
    basis = [(s, x) for s in FLIPS for x in BASE_POINTS if s == 0 or x != 53]
    extra = [(6, 53), (11, 53)]
    assert len(basis) == 37 and len(set(basis+extra)) == 39
    matrix = [row(*s) for s in basis]
    c, d = inverse_numerator(matrix)
    delta = Fraction(72*max_row_sum(c), abs(d))
    assert delta < 1

    r = [[Fraction(sum(u*v for u, v in zip(row(*s), column)), d)
          for column in zip(*c)] for s in extra]
    eta = (1+max_row_sum(r))*delta/(1-delta)
    entries = [abs(z) for line in r for z in line]
    error2 = 4*max(entries)*eta+2*eta**2
    a, b = r
    minors = [abs(a[i]*b[j]-a[j]*b[i]) for i, j in combinations(range(37), 2)]
    assert len(entries) == 74 and len(minors) == 666
    assert eta < Fraction(11, 10**11) < Fraction(2, 10**5) < min(entries)
    assert error2 < Fraction(41, 10**11) < Fraction(88, 10**9) < min(minors)
    print("Exact rational comparisons passed. Rounded displays:")
    print("delta=%.9g; eta=%.9g; smallest entry=%.9g" % (delta, eta, min(entries)))
    print("2x2 error <= %.9g; smallest absolute minor=%.9g" % (error2, min(minors)))
    print("PASS 1 + 74 + 666 = 741 possible deletions of two rows.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use normal Python, without -O.")
    universal()
    robust_numerical()
