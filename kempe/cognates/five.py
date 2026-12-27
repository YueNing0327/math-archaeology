"""Four-trial exception for five travel levels; exact checks for five.md.

Only stdlib. Run python -B kempe/cognates/five.py from the repository root.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product


RELATIVE = ((0, 0, 0, 0, 0), (0, 1, 2, 4, 7), (0, 2, 5, 6, 3))


def xor(a, b):
    return tuple(i ^ j for i, j in zip(a, b))


def volume(points):
    a, b, c, d = points
    # Translating by bitwise a is a Euclidean coordinate reflection.
    u, v, w = [tuple((z ^ a) >> i & 1 for i in range(3)) for z in (b, c, d)]
    return (u[0]*(v[1]*w[2] - v[2]*w[1]) - u[1]*(v[0]*w[2] - v[2]*w[0])
            + u[2]*(v[0]*w[1] - v[1]*w[0]))


def defects(points):
    return sum(volume(s) == 0 for s in combinations(points, 4))


def cube_check():
    five_sets = list(combinations(range(8), 5))
    for points in five_sets:
        even = sum(v.bit_count() % 2 == 0 for v in points)
        assert defects(points) == int(even not in (1, 4))
    assert sum(not defects(s) for s in five_sets) == 8
    print("Cube: 8 general and 48 singular sets of five distinct vertices")


def four_rows_check():
    # Only row pairs AB, AC, BD, CD general can possibly succeed, after row
    # permutations. Gauge-fix first row and first column to zero. Move the
    # unique minority of AB to the first column, order its rest as 1,2,4,7.
    a, b = RELATIVE[:2]
    candidates = [s for s in permutations(range(1, 8), 4) if not defects((0, *s))]
    histogram = Counter()
    for c0 in candidates:
        c = (0, *c0)
        if len(set(xor(b, c))) < 5:
            continue
        for bd in candidates:
            d = xor(b, (0, *bd))
            cd = xor(c, d)
            if len(set(d)) < 5 or len(set(cd)) < 5 or defects(cd):
                continue
            matrix = (a, b, c, d)
            row_loss = sum(defects(xor(*p)) for p in combinations(matrix, 2))
            col_loss = sum(defects(xor(*p)) for p in combinations(zip(*matrix), 2))
            histogram[row_loss, col_loss] += 1
    assert histogram == {(2, 7): 24}
    print("Normalized 4-row candidates with 4 general pairs:", dict(histogram))


def arrange(initial):
    """Return four sign boards for the supplied 3 by 5 starting position."""
    assert len(initial) == 3 and all(len(row) == 5 for row in initial)
    for b, c in combinations(range(3), 2):
        weight = [initial[b][j]*initial[c][j] for j in range(5)]
        if min(weight) != max(weight):
            break
    else:
        raise ValueError("rank-one sign board: four trials cannot suffice")
    a = 3-b-c
    order = sorted(range(5), key=weight.__getitem__)
    # Slots 1,3 are largest, 2,5 smallest, 4 median.
    slots = [order[i] for i in (4, 0, 3, 2, 1)]
    boards = [initial]
    for bit in range(3):
        board = [[0]*5 for _ in range(3)]
        for i, row in zip((a, b, c), RELATIVE):
            for j, value in zip(slots, row):
                board[i][j] = initial[i][j]*(-1 if value >> bit & 1 else 1)
        boards.append(board)
    return boards


def five_boards(r, initial):
    # Five-trial cyclic rule from design.md, renormalized at t=0.
    return [[[initial[i][j]*(-1 if (i+j) % 5 == t else 1)
              *(-1 if (i+j) % 5 == 0 else 1) for j in range(5)]
             for i in range(r)] for t in range(5)]


def exact_rank(columns):
    pivots = {}
    for column in columns:
        values = {key: Fraction(value) for key, value in column.items() if value}
        while values:
            key = max(values)
            leading = values[key]
            if key not in pivots:
                pivots[key] = {i: v/leading for i, v in values.items()}
                break
            for i, v in pivots[key].items():
                reduced = values.get(i, 0)-v*leading
                if reduced:
                    values[i] = reduced
                else:
                    values.pop(i, None)
    return len(pivots)


def identity_nullity(boards, differences, sums):
    """Build columns of 4x, 4xD from all radical and rational polynomial
    coefficients, including the unknown c0. No use of the cube criterion.
    """
    assert max(differences) < min(sums)
    r = len(differences)
    rows = list(product(range(r), range(5)))
    columns = [{(0, 0, 0, k+1): 4} for k in range(4)]
    for (i, j), (p, q) in combinations(rows, 2):
        a, b, c, d = differences[i], sums[j], differences[p], sums[q]
        rational = (-2*a*b*c*d, a*a+b*b+c*c+d*d, -2)
        left = (1 << i) ^ (1 << p)
        right = (1 << j) ^ (1 << q)
        if i == p:
            radical = (-a*a, 1)
        elif j == q:
            radical = (b*b, -1)
        else:
            radical = (1,)
        for k in range(4):
            col = {(0, 0, 0, k+f): v for f, v in enumerate(rational)}
            for t, board in enumerate(boards):
                factor = -2*board[i][j]*board[p][q]
                for f, v in enumerate(radical):
                    col[left, right, t, k+f] = factor*v
            columns.append(col)
    return len(columns)-exact_rank(columns)


def validate():
    cube_check()
    four_rows_check()
    # Verify the explicit rescue sum for all three by five initial boards
    # without factoring out any symmetries.
    separated = 0
    for entries in product((1, -1), repeat=15):
        first = [entries[j:j+5] for j in (0, 5, 10)]
        try:
            boards = arrange(first)
        except ValueError:
            assert all(first[i][j]*first[0][0] == first[i][0]*first[0][j]
                       for i in range(3) for j in range(5))
            separated += 1
            continue
        # The relation of a coplanar quadruple is v_i+v_j=v_k+v_l.
        # Test on the only coplanar pair using the four observations and
        # require a nonzero sum with the first signs restored.
        bad_count = 0
        for i, k in combinations(range(3), 2):
            base = [first[i][j]*first[k][j] for j in range(5)]
            codes = [sum((board[i][j]*board[k][j] != base[j]) << t
                         for t, board in enumerate(boards[1:])) for j in range(5)]
            assert len(set(codes)) == 5
            for quad in combinations(range(5), 4):
                if volume(tuple(codes[j] for j in quad)):
                    continue
                bad_count += 1
                for b in quad[1:]:
                    a = quad[0]
                    c, d = [h for h in quad[1:] if h != b]
                    if all(((codes[a] >> t) & 1)+((codes[b] >> t) & 1)
                           == ((codes[c] >> t) & 1)+((codes[d] >> t) & 1)
                           for t in range(3)):
                        assert base[a]+base[b] != base[c]+base[d]
                        break
                else:
                    raise AssertionError("expected a coplanar parallelogram")
        assert bad_count == 1
    assert separated == 128
    print("All 32,768 initial 3x5 boards: 128 rank-one, 32,640 rescued")
    sums = (7, 8, 9, 11, 14)
    for r in (3, 4, 5):
        diffs = (0, 1, 2, 3, 5)[:r]
        first = [[1]*5 for _ in range(r)]
        assert identity_nullity(five_boards(r, first), diffs, sums) == 0
        if r == 3:
            direct = [first]+[[[(-1)**((x >> t) & 1) for x in row]
                              for row in RELATIVE] for t in range(3)]
            assert identity_nullity(direct, diffs, sums) == 1
            first[1][0] = -1
            assert identity_nullity(arrange(first), diffs, sums) == 0
    print("Exact coefficient matrices including c0: passed (also with lower limit zero)")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O; assertions are part of this check.")
    validate()
