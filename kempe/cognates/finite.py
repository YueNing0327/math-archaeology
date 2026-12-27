"""Prove rank 37 with integer arithmetic; see design.md. No dependencies."""
from itertools import combinations, product
from math import isqrt

# Arm numbers here are 0..8. Columns: constant, then the lexicographic pairs.
ARMS = list(product((1, 3, 5), (9, 11, 13)))  # square roots of travel limits
FLIPS = {0: (), 6: (5, 7), 11: (4, 5, 8)}
BASE_POINTS = (26, 27, 29, 33, 39, 46, 53, 60, 67, 73, 77, 79, 80)
SCALE = 10**20


def row(setting, x):
    """Integer approximation to SCALE * 4*x * [1,D_01,D_02,...,D_78]."""
    q = [(x-u*u)*(v*v-x) for u, v in ARMS]
    if min(q) <= 0:
        raise ValueError("outside the common open stroke")
    sign = [-1 if i in FLIPS[setting] else 1 for i in range(9)]
    result = [4*x*SCALE]
    for i, j in combinations(range(9), 2):
        u, v = ARMS[i]
        w, z = ARMS[j]
        root = isqrt(q[i]*q[j]*SCALE**2)
        exact = ((u*v-w*z)**2+q[i]+q[j])*SCALE
        result.append(exact-2*sign[i]*sign[j]*root)
    return result


def inverse_numerator(matrix):
    """Fraction-free Gauss-Jordan, then explicitly check both integer factors."""
    n = len(matrix)
    assert all(len(r) == n for r in matrix)
    data = [r+[int(i == j) for j in range(n)] for i, r in enumerate(matrix)]
    previous = 1
    for j in range(n):
        k = next(i for i in range(j, n) if data[i][j])
        data[j], data[k] = data[k], data[j]
        pivot = data[j][j]
        for i in range(n):
            if i == j:
                continue
            old = data[i]
            updated = []
            for u, v in zip(old, data[j]):
                quotient, remainder = divmod(pivot*u-old[j]*v, previous)
                assert not remainder
                updated.append(quotient)
            data[i] = updated
        previous = pivot
    numerator = [r[n:] for r in data]
    assert previous
    for i, r in enumerate(numerator):
        for j, c in enumerate(zip(*matrix)):
            assert sum(x*y for x, y in zip(r, c)) == (previous if i == j else 0)
    return numerator, previous


def certificate(settings):
    matrix = [row(s, x) for s, x in settings]
    inverse, den = inverse_numerator(matrix)
    error = 72*max(sum(map(abs, r)) for r in inverse)
    return error, abs(den)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not use -O; the certificate requires assertions.")
    settings = [(s, x) for s in FLIPS for x in BASE_POINTS if s == 0 or x != 53]
    assert len(settings) == 37
    error, denominator = certificate(settings)
    print("settings:", settings)
    print("37 x 37: infinity-norm perturbation bound %.6g" % (error/denominator))
    assert error < denominator
    print("PASS: all 1369 integer product entries verified; strict bound < 1.")
