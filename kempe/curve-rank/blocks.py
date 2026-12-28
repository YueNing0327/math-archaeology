"""Exact finite checks for blocks.md, using only the Python standard library.

Run from repository root: python -B kempe/curve-rank/blocks.py
These tests illustrate the proof; they do not replace the general rank or
inverse-function arguments.
"""
from itertools import combinations
from math import comb, isqrt, prod


def blocks(k):
    """(first row, row count, column count), before optional transpose."""
    a = 1
    while a <= k:
        yield a, a, k//a
        a *= 2


def factor(h, w, r):
    return comb(r*(h+w+r)-1, r*min(h, w))


def upper(k, r):
    return prod(factor(h, w, r) for _, h, w in blocks(k))


def profiles(k, maximum):
    if k == 0:
        yield ()
    for t in range(1, min(k, maximum)+1):
        for rest in profiles(k-t, t):
            yield (t,)+rest


def check_cover():
    count = 0
    for k in range(1, 26):
        cells = {(i, j) for a, h, w in blocks(k)
                 for i in range(a, a+h) for j in range(1, w+1)}
        assert all((i, j) in cells for i in range(1, k+1)
                   for j in range(1, k//i+1))
        for t in profiles(k, k):
            assert all(i*width <= k and (i, width) in cells
                       for i, width in enumerate(t, 1))
            count += 1
    print("Dyadic cover: all", count, "profiles for 1 <= k <= 25.")


def check_counts():
    # Coefficients for exact total degree after separating each block.
    degree = 12
    for k in range(1, 41):
        for r in (1, 2, 3, 7):
            D = 0
            counts = [1]+[0]*degree
            for _, h, w in blocks(k):
                h, w = sorted((h, w))
                p, q = r*h, r*(w+r)
                D += p+q
                term = [comb(j+p, p)*comb(j+q-1, q-1) for j in range(degree+1)]
                bound = [factor(h, w, r)*comb(j+p+q-1, p+q-1)
                         for j in range(degree+1)]
                assert all(x <= y for x, y in zip(term, bound))
                counts = [sum(counts[i]*term[j-i] for i in range(j+1))
                          for j in range(degree+1)]
            assert all(sum(counts[:m+1]) <= upper(k, r)*comb(m+D, D)
                       for m in range(degree+1))
    print("Block count and convolution: 1 <= k <= 40, r = 1,2,3,7, degrees 0..12.")


def polynomial(roots):
    coeff = [1]
    for x in roots:
        out = [0]*(len(coeff)+1)
        for i, a in enumerate(coeff):
            out[i] -= x*a
            out[i+1] += a
        coeff = out
    return coeff


def invertible_mod(rows, prime):
    n = len(rows)
    assert all(len(row) == n for row in rows)
    m = [[x % prime for x in row] for row in rows]
    for i in range(n):
        pivot = next((k for k in range(i, n) if m[k][i]), None)
        if pivot is None:
            return False
        m[i], m[pivot] = m[pivot], m[i]
        inv = pow(m[i][i], -1, prime)
        for j in range(i+1, n):
            scale = m[j][i]*inv % prime
            for k in range(i, n):
                m[j][k] = (m[j][k]-scale*m[i][k]) % prime
    return True


def kernel_tests(A, B):
    # Same pivot vectors e_0,e_d and unprojected rows e_1,...,e_(d-1)
    # at every solution. Multiply projected vectors by a nonzero integer.
    assert A[-1] == B[-1] == 1
    pivot = A[0]-B[0]
    assert pivot
    result = []
    for i in range(1, len(A)-1):
        u = [0]*len(A)
        u[0], u[i], u[-1] = B[i]-A[i], pivot, A[i]*B[0]-B[i]*A[0]
        assert all(sum(x*y for x, y in zip(u, v)) == 0 for v in (A, B))
        result.append(u)
    return result


def readings(u, v):
    # Basis of the readout kernel: differences of symmetrized matrix units
    # with equal anti-diagonal index. A diagonal unit is counted twice.
    initial = {}
    samples = []
    for i in range(len(u)):
        for j in range(i, len(u)):
            x = u[i]*v[j]+u[j]*v[i]
            if i+j in initial:
                samples.append(x-initial[i+j])
            else:
                initial[i+j] = x
    return samples


def check_gram():
    roots = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    prime = 2**31-1
    assert all(prime % j for j in range(2, isqrt(prime)+1))
    for d in range(2, 7):
        k = d*(d-1)//2
        pool = roots[:2*d]
        count = 0
        for tail in combinations(pool[1:], d-1):
            red = (pool[0],)+tail
            blue = [x for x in pool if x not in red]
            rows = kernel_tests(polynomial(red), polynomial(blue))
            # Use the same columns in reverse order. The upper triangle
            # corresponds to i+j<=d, hence i*j<=k in the test table.
            cols = rows[::-1]
            tests = [readings(rows[i-1], cols[j-1])
                     for i in range(1, d) for j in range(1, d-i+1)]
            assert len(tests) == k and d*d//4 <= k
            # Nonzero mod a prime implies a nonzero integer determinant.
            assert invertible_mod(tests, prime)
            count += 1
        assert count == comb(2*d, d)//2 <= upper(k, 2)
        print(f"d={d}, k={k}: shared tests detect all {count} rank-two points.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    check_cover()
    check_counts()
    check_gram()
