"""Exact constant-coefficient designs for 2-by-m travel grids. See two-rows.md."""
from argparse import ArgumentParser
from itertools import combinations, product
from math import gcd
from random import Random


def capacity(trials, zero_lower=False, first_up=False, mixed=False):
    classes = 2**(trials-1)
    if first_up:
        return min(classes, 2*trials) + int(mixed and not zero_lower and trials != 4)
    extra = 1 if zero_lower else 2
    return max(min(classes+p, 2*trials+extra-p) for p in range(extra+1))


def rank(rows):
    """Rational rank of integer rows, with primitive normalization."""
    pivots = {}
    for row in rows:
        v = list(row)
        for i in range(len(v)):
            if v[i] == 0:
                continue
            if i not in pivots:
                pivots[i] = v
                break
            pivot = pivots[i]
            v = [pivot[i]*a-v[i]*b for a, b in zip(v, pivot)]
            factor = gcd(*v)
            if factor:
                v = [value//factor for value in v]
            else:
                break
    return len(pivots)


def valid(columns, sums, upper_signs, lower_signs, zero_lower):
    """Weighted rank and the rational residue of any collapsed rectangles."""
    trials = len(columns[0])
    upper = [v*v for v in sums]
    matrix = []
    for j, s in enumerate(columns):
        vector = [*s, *(upper[j]*a for a in s), 1]
        if not zero_lower:
            vector.append(upper[j]*upper_signs[j]*lower_signs[j])
        matrix.append(vector)
    for i, j in combinations(range(len(sums)), 2):
        multiplier = columns[i][0] * columns[j][0]
        if all(a == multiplier*b for a, b in zip(columns[i], columns[j])):
            vector = [0]*(2*trials) + [1-multiplier]
            if not zero_lower:
                orientation = upper_signs[i]*lower_signs[j]-multiplier*lower_signs[i]*upper_signs[j]
                vector.append(sums[i]*sums[j]*orientation)
            matrix.append(vector)
    return len(matrix) <= len(matrix[0]) and rank(matrix) == len(matrix)


def sign_column(trials, subset):
    return (1, *(1-2*int(i in subset) for i in range(1, trials)))


def opposite(column):
    return tuple(-x for x in column)


def paired_columns(trials, pivot=0):
    """Consecutive ordered pairs carry the singleton and complement patterns."""
    special = [pivot]+[i for i in range(trials) if i != pivot]
    universe = set(range(1, trials))
    columns = [None]*(2*trials)
    for i, j in enumerate(special):
        singleton = {i} if i else set()
        a = sign_column(trials, singleton)
        b = sign_column(trials, universe-singleton)
        columns[2*j:2*j+2] = (b, a) if i else (a, b)
    return columns


def candidates(trials, orientation, first_up):
    """Generate short candidate lists. All endpoint sums are in increasing order."""
    m = len(orientation)
    if trials <= 3:
        pool = [(1, *v) for v in product((1, -1), repeat=trials-1)]
        copies = m-len(pool)
        if copies <= 0:
            yield pool[:m]
            return
        order = list(range(m))
        if len(set(orientation)) == 2:
            j = next(i for i in order if orientation[i] != orientation[0])
            order[1], order[j] = order[j], order[1]
        out = [None]*m
        for i in range(copies):
            a, b = order[2*i:2*i+2]
            out[a] = pool[i]
            out[b] = pool[i] if i == 0 and orientation[a] != orientation[b] else opposite(pool[i])
        for i, j in enumerate(order[2*copies:], copies):
            out[j] = pool[i]
        yield out
        return
    base = paired_columns(trials)
    if m <= len(base):
        yield base[:m]
        return
    if trials == 4:  # m=9, no unused projective column
        augmented = base+[opposite(base[0])]
        yield augmented
        for j in range(1, 8):
            out = augmented.copy()
            out[j] = opposite(out[j])
            yield out
        return
    if first_up:  # m=2t+1, mixed. The leftmost endpoint is the extra column.
        for pivot in range(trials if trials == 5 else 1):
            base = paired_columns(trials, pivot)
            for subset in combinations(range(1, trials), 2):
                yield [sign_column(trials, subset), *base]
            if trials > 5:
                yield [sign_column(trials, {1, 2, 3}), *base]
        return
    extras = [sign_column(trials, s) for s in ((1, 2), (1, 3))][:m-len(base)]
    for signs in product((1, -1), repeat=len(extras)):
        yield base+[v if flag == 1 else opposite(v) for v, flag in zip(extras, signs)]


def plan(sums, upper_signs, lower_signs, zero_lower=False, first_up=False):
    m = len(sums)
    assert m and m == len(upper_signs) == len(lower_signs)
    assert min(sums) > 0 and sums == sorted(set(sums))
    assert set(upper_signs) | set(lower_signs) <= {-1, 1}
    orientation = [a*b for a, b in zip(upper_signs, lower_signs)]
    mixed = len(set(orientation)) > 1 and not zero_lower
    trials = next(t for t in range(1, m+1) if capacity(t, zero_lower, first_up, mixed) >= m)
    for columns in candidates(trials, orientation if not zero_lower else [1]*m, first_up):
        if first_up and not all(s[0] == 1 for s in columns):
            continue
        if valid(columns, sums, upper_signs, lower_signs, zero_lower):
            return list(zip(*columns))
    raise AssertionError((sums, upper_signs, lower_signs, zero_lower, first_up))


def full_distance_rank(tests, sums, upper_signs, lower_signs, zero_lower):
    """Independent expansion of 4*x*D in the square-root monomial basis.
    The two differences have absolute values 1 (or 0), 3. No reduced test matrix.
    """
    m = len(sums)
    arms = [(l, u*u, sign*diff*u) for diff, signs in
            ((0 if zero_lower else 1, upper_signs), (3, lower_signs))
            for l in [diff*diff] for u, sign in zip(sums, signs)]
    readings = list(combinations(range(2*m), 2))
    n = 1+len(readings)
    values = [[0]*n for _ in range(3)]
    values[1][0] = 4
    blocks = {}
    for col, (i, j) in enumerate(readings, 1):
        a, b, d = arms[i]
        c, e, f = arms[j]
        values[0][col] = (d-f)**2-a*b-c*e
        values[1][col] = a+b+c+e
        values[2][col] = -2
        boundary = frozenset((a, b)) ^ frozenset((c, e))
        factor = (b, -1) if b == e else ((-a, 1) if a == c else (1,))
        block = blocks.setdefault(boundary, [])
        block.append((col, i, j, factor))
    pivots = 0
    kernel = []
    for group in blocks.values():
        # Small dense radical block, then lift only its kernel to rational rows.
        k = len(group)
        rows = []
        for signs in tests:
            s = (1,)*m+tuple(signs)
            for d in range(len(group[0][3])):
                rows.append([s[i]*s[j]*factor[d] for col, i, j, factor in group])
        if rank(rows) == k:
            pivots += k
        else:
            for row in rows:
                v = [0]*n
                for coeff, (col, *_) in zip(row, group):
                    v[col] = coeff
                kernel.append(v)
    used = {i for row in kernel for i, x in enumerate(row) if x} | {0}
    return pivots+rank([[row[j] for j in used] for row in values+kernel]), n


def check():
    rng = Random(18780509)
    sizes = {False: [2, 4, 6, 9, 12, 14, 16, 18], True: [2, 3, 5, 8, 11, 13, 15, 17]}
    cases = 0
    for zero in (False, True):
        assert [capacity(t, zero) for t in range(1, 9)] == sizes[zero]
        for m in range(1, 23):
            for first_up in (False, True):
                for repetition in range(8):
                    sums = (list(range(9, 9+2*m, 2)) if not repetition
                            else sorted(rng.sample(range(6, 700), m)))
                    if repetition < 2:
                        top = bottom = [1]*m
                    else:
                        top = rng.choices((-1, 1), k=m)
                        bottom = rng.choices((-1, 1), k=m)
                    tests = plan(sums, top, bottom, zero, first_up)
                    actual, expected = full_distance_rank(tests, sums, top, bottom, zero)
                    assert actual == expected
                    cases += 1
    print("Full radical expansion vs weighted rank, m=1..22:", cases)
    schemes = 0
    for m in (4, 6, 9, 11):
        sums = list(range(9, 9+2*m, 2))
        for beta in product((-1, 1), repeat=m):
            first = m == 11
            tests = plan(sums, [1]*m, list(beta), False, first)
            assert len(tests) == {4: 2, 6: 3, 9: 4, 11: 5+int(len(set(beta)) == 1)}[m]
            schemes += 1
    print("All relative orientations, m=4,6,9 and first-up m=11:", schemes)
    designs = 0
    for m in range(2, 5):
        sums = list(range(9, 9+2*m, 2))
        for zero, mixed in ((False, False), (True, False), (False, True)):
            top = [1]*m
            bottom = [-1]+[1]*(m-1) if mixed else top
            patterns = list(product((1, -1), repeat=m))
            for first_up in (False, True):
                best = len(plan(sums, top, bottom, zero, first_up))
                for t in range(1, best+1):
                    success = False
                    for tests in combinations(patterns, t):
                        if first_up and tests[0] != patterns[0]:
                            continue
                        actual, expected = full_distance_rank(tests, sums, top, bottom, zero)
                        designs += 1
                        if actual == expected:
                            success = True
                            break
                    assert success == (t == best)
    print("Small optimality check, designs examined:", designs)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O: all checks require assertions.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--sums", type=int, nargs="+", help="increasing positive column sums")
    parser.add_argument("--zero-lower", action="store_true", help="one row has equal bar lengths")
    parser.add_argument("--first-up", action="store_true", help="require all elbows up in the first run")
    parser.add_argument("--top-reversed", type=int, nargs="*", default=[], help="1-based column numbers")
    parser.add_argument("--bottom-reversed", type=int, nargs="*", default=[], help="1-based column numbers")
    args = parser.parse_args()
    if args.sums is None:
        check()
    else:
        m = len(args.sums)
        if min(args.sums) <= 0 or args.sums != sorted(set(args.sums)):
            parser.error("Column sums must be positive and strictly increasing.")
        if any(i < 1 or i > m for i in args.top_reversed+args.bottom_reversed):
            parser.error("Column indices are 1-based and cannot exceed the number of columns.")
        top = [-1 if i+1 in args.top_reversed else 1 for i in range(m)]
        bottom = [-1 if i+1 in args.bottom_reversed else 1 for i in range(m)]
        tests = plan(args.sums, top, bottom, args.zero_lower, args.first_up)
        print("minimum settings:", len(tests))
        print("minimum poses (existence):", 1+m*(2*m-1))
        for i, row in enumerate(tests, 1):
            print("setting", i, "top", "+"*m, "bottom", "".join("+" if x == 1 else "-" for x in row))
