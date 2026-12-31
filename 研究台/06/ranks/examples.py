"""Integer checks for the explicit cut matrices in README.md. No dependencies."""
from fractions import Fraction
import json

# Row-major (a,b,c,d) -> (a+d,c+d,a,d,a+b,c-a,b-d), in source order.
U = [(1, 0, 0, 1), (0, 0, 1, 1), (1, 0, 0, 0), (0, 0, 0, 1),
     (1, 1, 0, 0), (-1, 0, 1, 0), (0, 1, 0, -1)]
ATOMS = [(0, 0, 1, 0), (0, 1, 0, 0), (1, -1, 1, -1)]


def kron(A, B):
    return [[x*y for x in a for y in b] for a in A for b in B]


def outer(a, b):
    return [[x*y for y in b] for x in a]


def plus(*matrices):
    return [[sum(column) for column in zip(*rows)] for rows in zip(*matrices)]


def product(A, B):
    cols = list(zip(*B))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in A]


def rank(A):
    # Incremental exact elimination over Q, hence the rank of this integer table over R.
    pivots = {}
    for row in A:
        v = list(map(Fraction, row))
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in pivots:
                pivots[j] = [x/v[j] for x in v]
                break
            v = [x-v[j]*y for x, y in zip(v, pivots[j])]
    return len(pivots)


def check(k, ell, X, expected_rank, expected_weight, expected_rows=None):
    # X already has the cut on its two axes; the encodings remove no rank.
    left = U if k == 1 else kron(U, U)
    right = U if ell == 1 else kron(U, U)
    if k not in (1, 2) or ell not in (1, 2) or len(X) != 4**k or any(
            len(row) != 4**ell for row in X):
        raise ValueError("Unexpected dimensions")
    table = product(product(left, X), zip(*right))
    rows = [sum(x != 0 for x in row) for row in table]
    r = rank(X)
    if (r, rank(table), sum(rows)) != (expected_rank, expected_rank, expected_weight):
        raise ValueError((k, ell, r, sum(rows)))
    result = dict(cut=[k, ell], cut_rank=r, weight=sum(rows))
    if expected_rows is not None:
        if rows != expected_rows:
            raise ValueError(rows)
        result["row_weights"] = rows
    return result


def examples():
    block22 = kron([[0, 1], [1, 1]], [[0, 1], [1, -1]])
    block14 = kron([[1, 0], [0, 0]], [[0, 1], [-1, 0]])
    pairs = kron(ATOMS, ATOMS)
    matching = plus(*(outer(a, a) for a in pairs))
    extra = plus(matching, outer(pairs[0], pairs[1]))
    # Replace three matched atoms at fixed second index 0 by one full-rank block.
    square = plus(kron(block22, outer(ATOMS[0], ATOMS[0])),
                  *(outer(a, a) for i, a in enumerate(pairs) if i % 3 != 0))
    unequal = plus(*(outer(a, b) for a, b in zip(ATOMS + [(1, 0, 0, 0)], pairs)))
    return [
        check(1, 1, block22, 4, 22, [4, 4, 4, 2, 2, 2, 4]),
        check(1, 1, block14, 2, 14, [2, 0, 2, 0, 4, 2, 4]),
        check(1, 2, unequal, 4, 40),
        check(2, 2, matching, 9, 144),
        check(2, 2, extra, 9, 160),
        check(2, 2, square, 10, 184),
        check(2, 2, kron(block14, block14), 4, 196),
    ]


if __name__ == "__main__":
    print(json.dumps(examples(), indent=2))
