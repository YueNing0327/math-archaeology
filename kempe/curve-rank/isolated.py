"""Exact finite tangent-space checks for isolated.md, standard library only.

    python -B kempe/curve-rank/isolated.py

All spans are over Q. A tensor e (x) f is flattened in row-major order.
Small cases use all minor differentials as an independent tangent check.
No sampling is used to certify an entire linear space of low-rank lines.
"""
from itertools import combinations
from math import gcd
from random import Random


def echelon(vectors):
    """Fraction-free elimination, keeping each pivot row primitive."""
    pivots = {}
    for row in vectors:
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in pivots:
                scale = gcd(*row)
                pivots[j] = tuple(a//scale for a in row)
                break
            p = pivots[j]
            row = tuple(p[j]*x-row[j]*y for x, y in zip(row, p))
    return pivots


def basis(vectors):
    return list(echelon(vectors).values())


def rank(vectors):
    return len(echelon(vectors))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def annihilator(vectors, n):
    """Integer basis of the rational annihilator in n coordinates."""
    rows = echelon(vectors)
    result = []
    for k in range(n):
        if k in rows:
            continue
        v = [int(i == k) for i in range(n)]
        for j in sorted(rows, reverse=True):
            p = rows[j]
            rhs = -dot(p, v)
            if rhs:
                g = gcd(rhs, p[j])
                v = [x*(p[j]//g) for x in v]
                v[j] = rhs//g
        result.append(tuple(v))
    return result


def intersection(a, b, n):
    return annihilator(annihilator(a, n)+annihilator(b, n), n)


def units(n):
    return [tuple(int(i == j) for j in range(n)) for i in range(n)]


def tensor(left, right):
    return [tuple(a*b for a in x for b in y) for x in left for y in right]


def linear_combination(coefficients, vectors):
    return tuple(dot(coefficients, column) for column in zip(*vectors))


def acted_by(rows, matrix):
    return [linear_combination(row, matrix) for row in rows]


def unflatten(vector, width):
    return [vector[j:j+width] for j in range(0, len(vector), width)]


def determinant(matrix):
    if not matrix:
        return 1
    return sum((-1)**j*x*determinant([row[:j]+row[j+1:] for row in matrix[1:]])
               for j, x in enumerate(matrix[0]) if x)


def minor_gradients(matrix, width):
    """Derivatives of every minor of order 1 + rank(matrix)."""
    k = rank(matrix)+1
    for I in combinations(range(len(matrix)), k):
        for J in combinations(range(width), k):
            v = [0]*(len(matrix)*width)
            for i, a in enumerate(I):
                for j, b in enumerate(J):
                    sub = [[matrix[u][v] for v in J if v != b] for u in I if u != a]
                    v[a*width+b] = (-1)**(i+j)*determinant(sub)
            yield tuple(v)


def tangent_constraints(matrix, projection, width):
    """Linear equations for projection * Delta tangent at projection * M."""
    mapped = acted_by(projection, matrix)
    left = annihilator(zip(*mapped), len(mapped))
    right = annihilator(mapped, width)
    equations = tensor(left, right)
    if len(matrix) <= 4 and width <= 4:
        gradients = list(minor_gradients(mapped, width))
        assert rank(equations+gradients) == rank(equations) == rank(gradients)
    return tensor(acted_by(left, projection), right)


def subspace_in_kernel(vectors, equations):
    return all(not dot(z, v) for z in equations for v in vectors)


def kernel_intersection_dimension(vectors, equations):
    return rank(vectors) - rank([tuple(dot(z, v) for v in vectors) for z in equations])


def sheared_axes(n, rng):
    """Independent, generally nonorthogonal changes of basis on the two sides."""
    axes = units(n)
    for _ in range(2*n):
        i, j = rng.sample(range(n), 2)
        k = rng.choice((-2, -1, 1, 2))
        axes[i] = tuple(a+k*b for a, b in zip(axes[i], axes[j]))
    rng.shuffle(axes)
    assert rank(axes) == n
    return axes


def check_instance(s, a, u_extra, c, w_in, w_extra, E, F, rng):
    """Start from an adapted basis but recompute all supports after mixing."""
    e, f = len(E), len(F)
    M = linear_combination([1]*s, [tensor([x], [y])[0] for x, y in zip(E[:s], F[:s])])
    matrix = unflatten(M, f)
    U = E[:a]+E[s:s+u_extra]
    W = F[:w_in]+F[a:a+c]+F[s:s+w_extra]
    p, q = annihilator(U, e), annihilator(W, f)
    A = basis(zip(*matrix))
    B = basis(matrix)
    C = intersection(A, U, e)
    T = basis(acted_by(p, matrix))
    R = intersection(T, W, f)
    assert len(A) == len(B) == s and len(T) == s-a
    assert len(C) == a and len(R) == c

    # Compute the LHS by annihilating the two tangent conditions and the
    # quotient image. Compute the RHS independently by its four summands.
    equations = (tangent_constraints(matrix, units(e), f)
                 + tangent_constraints(matrix, p, f) + tensor(p, q))
    lhs = e*f-rank(equations)
    L = basis(tensor(C, units(f))+tensor(units(e), R))
    rhs = L+tensor(U, B)+tensor(A, W)
    assert subspace_in_kernel(rhs, equations) and rank(rhs) == lhs
    assert len(L) == a*f+(e-a)*c
    gap = (s-a)*(len(W)-c)+(len(U)-a)*(s-c)
    assert lhs-len(L) == gap <= s*(len(U)+len(W)-a)

    # This is a subspace test, not just a finite check in the line parameter.
    # M and L lie in C (x) F + E (x) T: every M+t*Delta is a sum of matrices
    # of ranks at most a and s-a, and its projection has rank at most s-a.
    forbidden = tensor(annihilator(C, e), annihilator(T, f))
    assert subspace_in_kernel([M]+L, forbidden)
    if L:
        delta = linear_combination([rng.randrange(-4, 5) for _ in L], L)
        for t in (-3, 1, 2):
            test = unflatten(tuple(x+t*y for x, y in zip(M, delta)), f)
            assert rank(test) <= s and rank(acted_by(p, test)) <= s-a

    # Restrict to arbitrary small affine sections, including some tangent
    # and some transverse directions. Dimension must not increase mod L.
    V = basis(rng.sample(rhs, min(4, len(rhs))) +
              [tuple(rng.randrange(-3, 4) for _ in M) for _ in range(3)])
    joint = kernel_intersection_dimension(V, equations)
    lines = len(V)+len(L)-rank(V+L)
    assert 0 <= joint-lines <= gap
    return gap


def check_star(k, E, F):
    """[1 x^t; x 0], before/after the one-sided projected rank condition."""
    n = k+1
    M = unflatten(tensor(E[:1], F[:1])[0], n)
    V = [tuple(a+b for a, b in zip(x, y))
         for x, y in zip(tensor(E[:1], F[1:]), tensor(E[1:], F[:1]))]
    U, W = E[:1], F[:1]
    p, q = annihilator(U, n), annihilator(W, n)
    original = tangent_constraints(M, units(n), n) + tensor(p, q)
    projected = tangent_constraints(M, p, n)
    assert rank(acted_by(p, M)) == 0 and rank(V) == k
    assert kernel_intersection_dimension(V, original) == k
    assert kernel_intersection_dimension(V, original+projected) == 0
    # In adapted coordinates the principal 2x2 minors are -x_i^2, so the
    # origin is isolated in rank <= 1 even before the extra constraint.
    assert all(rank(unflatten(v, n)) == 2 for v in V)


def profiles(e, f):
    for s in range(1, min(e, f)+1):
        for a in range(s+1):
            for u_extra in range(e-s+1):
                for c in range(s-a+1):
                    for w_in in range(a+1):
                        for w_extra in range(f-s+1):
                            yield s, a, u_extra, c, w_in, w_extra


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled, without -O.")
    rng = Random(503)
    baseline = mixed = max_gap = 0
    for e, f in ((3, 4), (4, 3), (4, 4), (5, 6), (6, 5)):
        cases = list(profiles(e, f))
        if max(e, f) > 4:
            cases = rng.sample(cases, 15)
        for params in cases:
            gap = check_instance(*params, units(e), units(f), rng)
            baseline += 1
            max_gap = max(max_gap, gap)
            G, H = sheared_axes(e, rng), sheared_axes(f, rng)
            assert check_instance(*params, G, H, rng) == gap
            mixed += 1
    print(f"PASS: {baseline} adapted and {mixed} mixed rational examples; "
          f"maximum dim(kernel / L) = {max_gap}.")
    print("PASS: joint kernel = four-term span; whole L lies on rank-bounded "
          "lines; affine restrictions and exact dimension formula agree.")
    for k in range(1, 10):
        check_star(k, units(k+1), units(k+1))
        check_star(k, sheared_axes(k+1, rng), sheared_axes(k+1, rng))
    print("PASS: rank-one star, k=1..9, original defect k -> projected defect 0 "
          "in both coordinate systems.")


if __name__ == "__main__":
    main()
