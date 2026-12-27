"""Exact tests for budget.md. Python 3.11, no third-party dependencies.

Example: python -B kempe/cognates/budget.py 3 8 0 --boards
Specific endpoints: --low 1 4 9 --high 16 17 18 19 20 21 22 23
Use squared limits, not lengths. Long rods all at the same hub, all-up first.
"""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations
from math import comb, gcd
from random import Random


def cost(r, m, p):
    if not 3 <= r <= m or p < 0:
        raise ValueError("Need 3 <= r <= m, p >= 0")
    t = max(1+(m-1).bit_length(), m-m//(p+2))
    return (5 if (m, p) == (5, 3) else t), (p+1)*(1+comb(r*m, 2))


def mask_rank(words):
    pivots = {}
    for x in words:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def polynomial_remainder(u, v):
    while u.bit_length() >= v.bit_length():
        u ^= v << (u.bit_length()-v.bit_length())
    return u


def multiply(x, y, modulus):
    """Product in the finite field used solely to label trial settings."""
    z = 0
    while y:
        if y & 1:
            z ^= x
        x <<= 1
        y >>= 1
    return polynomial_remainder(z, modulus)


@lru_cache(None)
def field_modulus(degree):
    """Select a monic irreducible polynomial for a small experimental design."""
    assert degree >= 2
    for f in range((1 << degree)+1, 2 << degree, 2):
        x = 2
        for _ in range(degree//2):
            x = multiply(x, x, f)
            u, v = f, x ^ 2
            while v:
                u, v = v, polynomial_remainder(u, v)
            if u != 1:
                break
        else:
            return f
    raise AssertionError("No field representation")


def labels(m, k, t):
    """Distinct points in the (t-1)-dimensional binary affine space."""
    dim = t-1
    if k == 2:
        if m == 4:
            return [0, 1, 2, 3]
        first = [0]+[1 << i for i in range(dim)]
        return (first+[x ^ ((1 << dim)-1) for x in first])[:m]
    h = m-t
    assert h >= 1 and m >= k*h
    unit = [1 << i for i in range(h)]
    dual = unit*k + [0]*(m-k*h)
    if k % 2:
        if m > k*h:
            dual[-1] = (1 << h)-1
        else:
            assert h >= 2
            dual[h] = (1 << h)-1
            dual[2*h+1] ^= 1
    # Orthogonal complement of [I | P] in [P^T | I] form. Replace last
    # row by all-ones; it supplies the all-up trial.
    points = [0]*m
    for j in range(t-1):
        points[h+j] = 1 << j
        for i in range(h):
            if dual[h+j] >> i & 1:
                points[i] |= 1 << j
    return points


def design(r, m, p):
    """All-up first; each bit flags an elbow down in a subsequent setting."""
    t, _ = cost(r, m, p)
    k = p+2
    if t == m or (m == k and m % 2):
        q = m if m % 2 else m-1
        def value(i, j):
            neg = 1 << ((i+j) % q) if i < q and j < q else 0
            bits = neg >> 1
            return (bits & ((1 << (t-1))-1)) ^ (((1 << (t-1))-1) if neg & 1 else 0)
        return [[value(i, j) for j in range(m)] for i in range(r)]
    pts = labels(m, k, t)
    f = field_modulus(t-1)
    return [[multiply(x, y, f) for y in pts] for x in pts[:r]]


def differences(table):
    for row1, row2 in combinations(table, 2):
        yield tuple(x ^ y for x, y in zip(row1, row2))


def exact_rank(vectors):
    """Rank over Q by primitive integer elimination."""
    basis = {}
    for col in vectors:
        row = list(col)
        for j in range(len(row)):
            a = row[j]
            if not a:
                continue
            if j not in basis:
                basis[j] = row
                break
            ref = basis[j]
            row = [x*ref[j]-a*y for x, y in zip(row, ref)]
            divisor = gcd(*row)
            if not divisor:
                break
            row = [x//divisor for x in row]
    return len(basis)


def root_loss(words, marks, t, p):
    """Direct coefficient comparison of sum_i v_i (x-z_i) c_i(x) = 0."""
    vectors = []
    for word, z in zip(words, marks, strict=True):
        signs = [1]+[1-2*((word >> bit) & 1) for bit in range(t-1)]
        for degree in range(p+1):
            vectors.append([0]*(degree*t)+[-z*s for s in signs]+signs+[0]*((p-degree)*t))
    return len(vectors)-exact_rank(vectors)


def nullity(table, lower, upper, t, p):
    """Counts undetectable relations for actual integer marks and all-up first."""
    ans = 0
    for side, marks in ((table, upper), (list(zip(*table)), lower)):
        for words in differences(side):
            if side is table:
                ans += (p+1)*sum(x == y for x, y in combinations(words, 2))
            ans += root_loss(words, marks, t, p)
    return ans


def find_verified(r, m, p, lower, upper, tries=16):
    """Seek an optimal design by reassigning labels. Return None if inconclusive."""
    t, _ = cost(r, m, p)
    template = design(r, m, p)
    rows, cols = list(range(r)), list(range(m))
    random = Random(1878)
    for n in range(tries):
        table = [[template[i][j] for j in cols] for i in rows]
        if nullity(table, lower, upper, t, p) == 0:
            return n+1, table
        random.shuffle(rows)
        random.shuffle(cols)
    return None


def print_boards(table, t):
    for board in range(t):
        print("All up" if board == 0 else f"Trial {board+1}")
        for row in table:
            print(" ".join("-" if board and (v >> (board-1)) & 1 else "+" for v in row))


def check_labels():
    count = 0
    for m in range(3, 81):
        for k in range(2, m+2):
            t, _ = cost(m, m, k-2)
            if t == m or (m == k and m % 2):
                continue
            pts = labels(m, k, t)
            assert len(set(pts)) == m and all(0 <= z < 1 << (t-1) for z in pts)
            lifted = [(v << 1)+1 for v in pts]
            if k == 2:
                for group in (lifted[:t], lifted[t:]):
                    assert mask_rank(group) == len(group)
            else:
                h = m-t
                for start in range(0, k*h, h):
                    assert mask_rank(lifted[:start]+lifted[start+h:]) == t
            count += 1
    print("Binary label plans checked up to 80 columns:", count)


def verify():
    check_labels()
    rng = Random(1876)
    cases = 0
    for m in range(3, 14):
        for k in range(2, m+2):
            t, _ = cost(m, m, k-2)
            table = design(m, m, k-2)
            assert all(table[i][j] == table[j][i] for i in range(m) for j in range(m))
            marks = sorted(rng.sample(range(1, 100000), m))
            for words in differences(table):
                assert all(0 <= q < 1 << (t-1) for q in words)
                assert len(set(words)) == m
                # Full ordinary rank suffices at every degree. Otherwise
                # verify the coefficient system directly for these marks.
                if mask_rank([(w << 1)+1 for w in words]) < m:
                    assert root_loss(words, marks, t, k-2) == 0, (m, k, t, words)
                cases += 1
    print("Square grids, 3..13 columns, exact tests of row pairs:", cases)
    # A failed assignment, followed by a successful reassignment.
    r, m, p = 3, 8, 0
    lo = [1, 4, 9]
    hi = list(range(16, 24))
    table = design(r, m, p)
    t = 4
    table = [[row[table[1].index(j)] for j in range(8)] for row in table]
    assert table[0] == [0]*8 and table[1] == list(range(8))
    loss = nullity(table, lo, hi, t, p)
    assert loss > 0
    print("Ordered three-bit labels, dimension of false identities:", loss)
    found = find_verified(r, m, p, lo, hi)
    assert found is not None
    print("Same endpoints, certified zero-loss design (relative words):", found[1])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("shape", nargs="*", type=int, help="rows columns degree")
    parser.add_argument("--boards", action="store_true")
    parser.add_argument("--low", type=int, nargs="+")
    parser.add_argument("--high", type=int, nargs="+")
    args = parser.parse_args()
    if not args.shape:
        if not __debug__:
            parser.error("Do not use -O for checks")
        return verify()
    if len(args.shape) != 3:
        parser.error("Pass r m p together")
    r, m, p = args.shape
    if not 3 <= r <= m or p < 0:
        parser.error("Need 3 <= r <= m, p >= 0")
    t, n = cost(r, m, p)
    print(f"Generic minimum settings (all-up first): {t}; minimum poses: {n}.")
    if args.low or args.high:
        if not (args.low and args.high and len(args.low) == r and len(args.high) == m
                and 0 <= min(args.low) and max(args.low) < min(args.high)
                and len(set(args.low + args.high)) == r+m):
            parser.error("Need r distinct nonnegative lows strictly below m distinct highs")
        result = find_verified(r, m, p, args.low, args.high)
        if result is None:
            print("No verified assignment among attempted permutations. Inconclusive.")
            return
        tries, board = result
        print(f"Actual squared endpoints verified exactly on assignment {tries}.")
    elif args.boards:
        board = design(r, m, p)
        print("Generic template, actual endpoints not tested.")
    if args.boards:
        print_boards(board, t)


if __name__ == "__main__":
    main()
