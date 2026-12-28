"""Exact Gram and boundary checks for lens-check.md. Python 3.11+ only.

Parseval samples use integer coefficients (the last printed ratios are floats).
The two existence certificates use integer arithmetic and rational Bernstein
coefficients, and do not use the asymptotic theorem or floating-point tests.
"""
from fractions import Fraction as Q
from math import comb, sqrt

if __package__:
    from . import plane
else:
    import plane


def directions(X, Y):
    """Flattened coefficient matrices for twice U and twice V of plane.md."""
    xx = plane.product(X, X)
    xy = plane.product(X, Y)
    yy = plane.product(Y, Y)
    return plane.relation(xx, yy), plane.relation(plane.combine(1, xx, 1, yy), xy)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def gram(a, b):
    return dot(a, a), dot(a, b), dot(b, b)


def substitution(W, eps, p, q, den):
    # Apply (1-t,q-p*t) after (W,t*W+eps). p/den and q/den are actual parameters.
    s, t = tuple(W)+(0,), (eps,)+tuple(W)
    return directions(plane.combine(den, s, -den, t), plane.combine(q, s, -p, t))


def check_plane():
    A, B = directions((1, 0), (0, 1))
    assert gram(A, B) == (6, -8, 36)
    # R(z) from the top-power row is z^2.
    assert A[-5:] == (-1, 0, 0, 0, 0)
    assert B[-5:] == (0, 0, -1, 0, 0)


def integer_weight(N, power):
    """Exponent 1/power; the dyadic coefficient differs by <2^(-N-16)."""
    b = 2**(N+16)
    lo, hi = 0, b
    while hi-lo > 1:
        j = (lo+hi)//2
        if j**power*N <= b**power:
            lo = j
        else:
            hi = j
    assert lo**power*N <= b**power < (lo+1)**power*N
    return [2*b*comb(2*N, k)+b*int(k == 0)
            + (0 if k % 2 else (-1)**(k//2)*(lo << (N+1))*comb(N, k//2))
            for k in range(2*N+1)]


def parseval(W):
    # Moments of |W|^8 on the unit circle from autocorrelations of W^4.
    seq = plane.product(W, W, W, W)
    r = [dot(seq, seq[k:]) for k in range(5)]
    a, b = substitution((1,), 0, 0, 2, 1)
    def inner(A, B):
        return sum(x*y*r[abs(i//5-j//5)]*r[abs(i%5-j%5)]
                   for i, x in enumerate(A) for j, y in enumerate(B))
    return inner(a, a), inner(a, b), inner(b, b)


def check_peak():
    for power in (32, 8):
        print(f"Peak samples: coefficient near N^(-1/{power}), z=1+i")
        for N in (2, 4, 8, 16, 32, 64, 128):
            W = integer_weight(N, power)
            xx, xy, yy = parseval(W)
            assert xx > 0 and xx*yy > xy*xy
            if N <= 8:
                assert gram(*substitution(W, 0, 0, 2, 1)) == (xx, xy, yy)
            print(f"N={N:3d}: shape {xy/xx:.6f} + {sqrt((xx*yy-xy*xy)/(xx*xx)):.6f}i")


def determinant(M):
    """Bareiss elimination with exact divisions."""
    a = [row[:] for row in M]
    sign, prev = 1, 1
    for i in range(len(a)-1):
        if a[i][i] == 0:
            j = next((j for j in range(i+1, len(a)) if a[j][i]), None)
            if j is None:
                return 0
            a[i], a[j] = a[j], a[i]
            sign *= -1
        pivot = a[i][i]
        for r in range(i+1, len(a)):
            for c in range(i+1, len(a)):
                v = a[r][c]*pivot-a[r][i]*a[i][c]
                assert v % prev == 0
                a[r][c] = v//prev
        prev = pivot
    return sign*a[-1][-1]


def resultant(p):
    """Resultant of the polynomial p and its derivative."""
    n = len(p)-1
    dp = [i*p[i] for i in range(1, n+1)]
    S = [[0]*i+p[::-1]+[0]*(n-2-i) for i in range(n-1)]
    S += [[0]*i+dp[::-1]+[0]*(n-1-i) for i in range(n)]
    return determinant(S)


def reconstruct(values, scale):
    """Recover ascending power coefficients from samples at j/scale."""
    a = [Q(0)]*len(values)
    term = [Q(1)]
    for j in range(len(values)):
        for i, c in enumerate(term):
            a[i] += values[0]*c
        values = [y-x for x, y in zip(values, values[1:])]
        term = plane.product(term, [-Q(j, j+1), Q(scale, j+1)])
    return a


def bernstein(a):
    n = len(a)-1
    return [sum(c*Q(comb(i, k), comb(n, k)) for k, c in enumerate(a[:i+1]))
            for i in range(n+1)]


def check_roots(W):
    assert W == [64, 64, 32, 64, 48]
    assert resultant(W) != 0
    values = []
    for r in range(10):
        tmp = list(plane.product(W, [-r, 1]))
        tmp[0] -= 1
        values.append(resultant(tmp))
    # 9-by-9 determinant with entries affine in r: degree <=9.
    coefs = reconstruct(values, 1)
    assert coefs[-1] == 0
    coefs.pop()

    def shift(origin, sign):
        # Substitute r=origin+sign*x
        return [sum(coefs[j]*comb(j, i)*origin**(j-i)*sign**i
                    for j in range(i, len(coefs))) for i in range(len(coefs))]
    tests = [shift(0, 1), shift(-2, -1),
             bernstein(shift(0, -1)), bernstein(shift(-1, -1))]
    assert all(min(row) > 0 for row in tests)
    print("All real members of the quintic pencil have simple roots.")
    print("Resultant coefficient minima:", ", ".join(str(min(row)) for row in tests))


def check_rectangle(W, eps, pmin, pmax, qmin, qmax, den, ratio=2):
    """Exact signs for the full boundary, not a numerical zero search."""
    assert pmin < pmax < qmin < qmax and den > 0
    margins = []
    for variable in (0, 1):
        for side in (0, 1):
            values = []
            for i in range(17):
                # p is fixed on the first two sides, q on the other two.
                a = 16*side if variable == 0 else i
                b = i if variable == 0 else 16*side
                p = pmin*(16-a)+pmax*a
                q = qmin*(16-b)+qmax*b
                x, y, z = gram(*substitution(W, eps, p, q, 16*den))
                assert x*z > y*y
                values.append((2*side-1)*(y if variable == 0 else z-ratio**2*x))
            # Each transformed degree-four form has parameter degree <=4.
            # A matrix has degree <=8; each Gram entry has degree <=16.
            coefs = bernstein(reconstruct(values, 16))
            assert min(coefs) > 0
            margin = (min(coefs)*10**6)//max(coefs)
            assert margin > 0
            margins.append(margin)
    print(f"Degree {8*len(W)}, length ratio {ratio}: all four boundary signs certified. "
          f"Min/max ratios times 10^6, rounded down: {margins}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    check_plane()
    check_peak()
    check_rectangle([1], 0, -11, -9, 21, 23, 10, ratio=1)
    check_rectangle([1], 0, -151, -148, 298, 301, 100)
    weight = [64, 64, 32, 64, 48]
    check_roots(weight)
    check_rectangle(weight, -1, -1, 1, 4, 8, 4)
