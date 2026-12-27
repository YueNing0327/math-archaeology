"""Exact finite checks and usable low-rank lifts for continuous.md and even.md.

No root finder or floating-point tolerance. Coefficients in increasing order.
Even-degree iteration is rational for rational input; the limit may be real.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from random import Random


def multiply(p, q):
    result = [0]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            result[i+j] += a*b
    return result


def sym(p, q):
    """Matrix of the product of the two polynomial readings."""
    return [[Q(p[i]*q[j]+p[j]*q[i], 2) for j in range(len(p))]
            for i in range(len(p))]


def combine(a, b, weight=1):
    return [[x+weight*y for x, y in zip(u, v)] for u, v in zip(a, b)]


def norm(p):
    return sum(map(abs, p))


def matrix_norm(m):
    return sum(map(norm, m))


def project(h):
    f = [0]*(2*len(h)-1)
    for i, row in enumerate(h):
        for j, value in enumerate(row):
            f[i+j] += value
    return f


def check_degree(f):
    if len(f) < 3 or len(f) % 2 == 0:
        raise ValueError("Pass exactly 2d+1 coefficients, padded with zeros.")
    return len(f)//2


def linear_lift(f):
    """Exact for every d >= 1. Rank at most 4."""
    d = check_degree(f)
    first, last = [1]+[0]*d, [0]*d+[1]
    return combine(sym(first, list(f[:d])+[0]), sym(last, f[d:]))


def iterated_lift(f, rounds=6):
    """Rank-3 lift for even d. Also return the actual l1 residual."""
    d = check_degree(f)
    if d % 2 or rounds < 0:
        raise ValueError("Require even d and nonnegative iteration count.")
    size = norm(f)
    if not size:
        return linear_lift(f), 0
    normalized = [-Q(a, 8*size) for a in f]
    u, w = [0]*d, [0]*(d+1)
    for _ in range(rounds):
        terms = [x-y for x, y in zip(normalized, multiply(u, w)+[0])]
        u, w = terms[:d], terms[d:]
        assert norm(u)+norm(w) <= Q(1, 4)
    a, b = u+[1], [w[0]+1]+w[1:]
    h = [[-8*size*x for x in row] for row in sym(a, b)]
    h[d//2][d//2] += 8*size
    err = norm([x-y for x, y in zip(project(h), f)])
    assert err <= Q(size, 4**rounds)
    return h, err


def rank(matrix):
    a = [list(map(Q, row)) for row in matrix]
    r = 0
    for j in range(len(a)):
        k = next((i for i in range(r, len(a)) if a[i][j]), None)
        if k is None:
            continue
        a[r], a[k] = a[k], a[r]
        for i in range(r+1, len(a)):
            if a[i][j]:
                scale = a[i][j]/a[r][j]
                a[i] = [x-scale*y for x, y in zip(a[i], a[r])]
        r += 1
    return r


def pair_lift(roots, group):
    a, b = [1], [1]
    for j, value in enumerate(roots):
        if j in group:
            a = multiply(a, [-value, 1])
        else:
            b = multiply(b, [-value, 1])
    return sym(a, b)


def check_switch():
    jumps = 0
    for k in range(3):
        roots = [-3, -1, 1, 3]
        roots[k] = roots[k+1] = (roots[k]+roots[k+1])//2
        required = pair_lift(roots, (k, k+1))
        for j in (1, 2, 3):
            limit = pair_lift(roots, (0, j))
            assert project(limit) == project(required)
            assert rank(limit) == rank(required) == 2
            split = (k in (0, j)) != (k+1 in (0, j))
            assert (required != limit) == split
            jumps += split
    assert jumps == 6
    print("Quartic: 3 continuous routes and 6 forced jumps at collision.")


def signed_degree(d):
    # Keep the first root in group A to count unordered partitions once.
    total = 0
    for tail in combinations(range(1, 2*d), d-1):
        inversions = sum(tail) - d*(d-1)//2
        total += (-1)**inversions
    assert 2*total == comb(d, d//2)
    return total


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    check_switch()
    print("Signed counts:", [(d, signed_degree(d)) for d in range(2, 11, 2)])
    rng = Random(214)
    linear, nonlinear = 0, 0
    for d in range(1, 13):
        size = 2*d+1
        previous = [0]*size
        previous_h = linear_lift(previous)
        samples = [[0]*size, [1]+[0]*(size-1), [0]*(size-1)+[1]]
        samples += [[rng.randrange(-5, 6) for _ in range(size)] for _ in range(6)]
        for f in samples:
            h = linear_lift(f)
            assert rank(h) <= 4 and project(h) == f
            linear += 1
            if d % 2:
                continue
            for steps in (1, 3, 6):
                approx, err = iterated_lift(f, steps)
                assert rank(approx) <= 3 and err*4**steps <= norm(f)
                nonlinear += 1
            distance = norm([x-y for x, y in zip(f, previous)])
            assert matrix_norm(combine(previous_h, approx, -1)) <= 24*distance
            previous, previous_h = f, approx
    print(f"Exact arithmetic: {linear} linear lifts, {nonlinear} rank-3 iterates.")


if __name__ == "__main__":
    main()
