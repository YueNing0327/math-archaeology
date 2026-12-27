"""Three fixed assemblies of a 3x3 grid; exact full-stroke classification.

Board mask: bit i (starting at zero) is 1 when elbow i+1 is down.
All outputs are canonical masks in [0,255], i.e. elbow 9 up.
No third-party modules. Run directly to verify the counts and rank test.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb

ROWS = (1, 3, 5)       # a-b, not its square
COLS = (9, 11, 13)     # a+b, not its square
PAIRS = tuple(combinations(range(3), 2))
RECTANGLES = tuple((*ab, *cd) for ab, cd in product(PAIRS, repeat=2))
RECT_MASKS = tuple(sum(1 << (3*i+j) for i in (a, b) for j in (c, d))
                   for a, b, c, d in RECTANGLES)
ALL = (1 << 9)-1


def canonical(mask):
    """Forget a simultaneous mirror reflection, and nothing else."""
    if not isinstance(mask, int) or not 0 <= mask <= ALL:
        raise ValueError("Expected a nine-bit nonnegative board mask")
    return min(mask, ALL ^ mask)


def quotient(mask):
    """Parity on the four rectangles containing the top left cell."""
    m = canonical(mask)
    return sum(((m & RECT_MASKS[i]).bit_count() % 2) << k
               for k, i in enumerate((0, 1, 3, 4)))


QUOTIENT = tuple(map(quotient, range(256)))
FIBERS = tuple(tuple(m for m in range(256) if QUOTIENT[m] == q) for q in range(16))
PARITY = tuple(sum(((fiber[0] & mask).bit_count() % 2) << i
                   for i, mask in enumerate(RECT_MASKS)) for fiber in FIBERS)


def products(rows, cols):
    """Products that determine whether the two remaining equations coincide."""
    if (len(rows) != 3 or len(cols) != 3 or len(set(rows)) != 3 or len(set(cols)) != 3
            or min(rows) < 0 or max(rows) >= min(cols)):
        raise ValueError("Require 3 distinct nonnegative row differences below 3 distinct sums")
    return tuple(rows[a]*rows[b]*cols[c]*cols[d] for a, b, c, d in RECTANGLES)


def collision_mask(labels):
    a, b, c = (PARITY[q] for q in labels)
    return ALL ^ ((a ^ b) | (a ^ c))


def _passes(labels, prods):
    common = collision_mask(labels)
    k = common.bit_count()
    if k == 0:
        return True
    if k > 2 or (PARITY[labels[0]] & common) != common:
        return False
    if k == 1:
        return True
    return prods[(common & -common).bit_length()-1] != prods[common.bit_length()-1]


def full_rank(masks, rows=ROWS, cols=COLS):
    """True iff some 37 poses can be independent; not a conditioning test."""
    return _passes(tuple(map(quotient, masks)), products(rows, cols))


def valid_classes(rows=ROWS, cols=COLS):
    """All unordered triples of four-bit labels, one per rank class."""
    prods = products(rows, cols)
    for labels in combinations(range(16), 3):
        if _passes(labels, prods):
            yield labels


def triples(anchor=None, rows=ROWS, cols=COLS):
    """Yield all passing unordered triples once, optionally containing one mask.

    anchor=0 means one of the settings must be all positive. Tuple order is
    numerical, NOT the execution order. Pass integer or Fraction endpoint data.
    """
    fixed = None if anchor is None else canonical(anchor)
    for labels in valid_classes(rows, cols):
        if fixed is not None and QUOTIENT[fixed] not in labels:
            continue
        choices = [(fixed,) if fixed is not None and q == QUOTIENT[fixed]
                   else FIBERS[q] for q in labels]
        for masks in product(*choices):
            yield tuple(sorted(masks))


def direct_rank(masks, rows=ROWS, cols=COLS):
    """Independent rational elimination of all 37 coefficient columns.

    Include both square-root and rational coefficients; do not use quotient,
    collision count, or the two remaining equations shortcut.
    """
    columns = [{(0, 0, 0, 1): 4}]  # column 4*x for the intercept
    for i, j in combinations(range(9), 2):
        r, s = divmod(i, 3)
        u, v = divmod(j, 3)
        a, b, c, d = rows[r], cols[s], rows[u], cols[v]
        left, right = (1 << r) ^ (1 << u), (1 << s) ^ (1 << v)
        col = {(0, 0, 0, 0): -2*a*b*c*d,
               (0, 0, 0, 1): a*a+b*b+c*c+d*d,
               (0, 0, 0, 2): -2}
        scalar = (-a*a, 1) if r == u else (b*b, -1) if s == v else (1,)
        for trial, mask in enumerate(masks):
            sign = 1 if ((mask >> i) ^ (mask >> j)) & 1 else -1
            for power, coef in enumerate(scalar):
                col[left, right, trial, power] = 2*sign*coef
        columns.append(col)
    pivots = {}
    for col in columns:
        data = {k: Fraction(v) for k, v in col.items() if v}
        while data:
            key = max(data)
            value = data[key]
            if key not in pivots:
                pivots[key] = {k: v/value for k, v in data.items()}
                break
            for k, v in pivots[key].items():
                new = data.get(k, 0)-value*v
                if new:
                    data[k] = new
                else:
                    data.pop(k, None)
    return len(pivots)


@lru_cache(None)
def pair_rank(a, b):
    """Two-setting rank on the integer grid, using four-bit labels."""
    return direct_rank((FIBERS[a][0], FIBERS[b][0]))


def independent_capacity(masks):
    """Maximum equal number of independently chosen positions per setting
    such that EVERY 37 rows are independent (original integer grid only).
    Return 0 if even full rank is impossible.
    """
    labels = sorted(map(quotient, masks))
    if not _passes(labels, products(ROWS, COLS)):
        return 0
    return min(pair_rank(a, b) for a, b in combinations(labels, 2))//2


def verify():
    assert all(len(group) == 16 for group in FIBERS)
    for mask in range(512):
        parity = sum(((mask & r).bit_count() % 2) << i for i, r in enumerate(RECT_MASKS))
        assert PARITY[quotient(mask)] == parity
    assert tuple(map(quotient, (0, 160, 304))) == (0, 6, 11)
    assert full_rank((0, 160, 304)) and full_rank((0, 160, 207))
    # Lines in PG(3,2), equivalently 2-dimensional linear subspaces.
    lines = {tuple(sorted((i, j, i ^ j))) for i, j in combinations(range(1, 16), 2)}
    shape = Counter(collision_mask((0, i, j)).bit_count() for i, j, _ in lines)
    assert shape == {0: 2, 1: 9, 2: 18, 3: 6}
    classes = list(valid_classes())
    assert Counter(collision_mask(q).bit_count() for q in classes) == {0: 32, 1: 72, 2: 72}
    by_anchor = Counter(q for labels in classes for q in labels)
    assert all(by_anchor[q] == {0: 6, 4: 24, 6: 51}[PARITY[q].bit_count()]
               for q in range(16))
    assert sum(1 for _ in triples()) == 720896
    assert len(set(triples(0))) == 1536
    assert min(direct_rank(fiber[:1]) for fiber in FIBERS) == 22
    ranks = Counter(tuple(sorted(pair_rank(a, b) for a, b in combinations(q, 2)))
                    for q in classes)
    assert ranks == {(32, 32, 36): 72, (32, 35, 36): 36, (32, 36, 36): 36,
                     (34, 34, 36): 6, (35, 35, 35): 6, (35, 36, 36): 18,
                     (36, 36, 36): 2}
    assert {q for q in classes if min(pair_rank(a, b) for a, b in combinations(q, 2)) == 36} == {
        (6, 11, 13), (7, 9, 14)}
    assert independent_capacity((0, 160, 304)) == 17
    assert independent_capacity((10, 20, 33)) == 18
    assert {independent_capacity(tuple(FIBERS[i][0] for i in q))
            for q in classes if 0 in q} == {17}
    print("Effective board triples:", comb(256, 3), "full rank:", len(classes)*16**3)
    print("Passing quotient triples by collision count:", dict(sorted(
        Counter(collision_mask(q).bit_count() for q in classes).items())))
    print("Passing triples through one fixed board with 0, 4, 6 negative rectangles:",
          [16**2*n for n in (6, 24, 51)])
    print("Capacity by counts of labels (independent positions):",
          dict(sorted(Counter(min(v)//2 for v in ranks.elements()).items())))
    for rows, cols in ((ROWS, COLS), (ROWS, (9, 15, 17)), ((0, 3, 5), COLS)):
        histogram = Counter()
        for labels in combinations_with_replacement(range(16), 3):
            masks = tuple(FIBERS[q][(7*q+5*i) % 16] for i, q in enumerate(labels))
            rank = direct_rank(masks, rows, cols)
            assert (rank == 37) == full_rank(masks, rows, cols), (rows, cols, masks, rank)
            histogram[rank] += 1
        assert sum(histogram.values()) == 816
        assert histogram[37] == len(list(valid_classes(rows, cols)))
        print("Direct rank histogram (816 quotient multisets):", rows, cols,
              dict(sorted(histogram.items())))
    assert len(list(valid_classes(ROWS, (9, 15, 17)))) == 172
    counter = next(q for q in classes if not _passes(q, products(ROWS, (9, 15, 17))))
    print("Resonance example, labels / masks:", counter, tuple(FIBERS[q][0] for q in counter))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    verify()
