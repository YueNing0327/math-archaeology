"""Seven-direction obstruction and eight-to-seven certificate; Python 3.10+.
All Gram surrogates and inequalities below use integers.  No cached input.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import factorial, isqrt

D = 10**30
N = 30
MILLION = 10**6
LEFT = (1000, 1107, 1291, 1481, 1675, 1858, 1950)
X = tuple(t for a in LEFT for t in (a, a + 50))
SIGN = tuple((-1)**((i + 1) // 2) for i in range(14))
ANCHOR = (1000, 1050, 1201, 1342, 1493, 1666, 1791, 1950, 2000)
MARGIN, DEFECT, PRICE, DELETE, BLOCK = 564, 591, 253, 636, 1400


def require(condition):
    if not condition:
        raise ArithmeticError("certificate failed")


@lru_cache(None)
def gram(a, b):
    """Integer numerator for v(a/1000) and v(b/1000), denominator D."""
    if a > b:
        return gram(b, a)
    den = 4 * 1000**2
    return sum((D * den) // (factorial(j) * factorial(k)
                             * (den + (j*a - k*b)**2))
               for j in range(1, N + 1) for k in range(1, N + 1))


def dot(x, y):
    require(len(x) == len(y))
    return sum(a*b for a, b in zip(x, y))


def submatrix(matrix, indices):
    return [[matrix[i][j] for j in indices] for i in indices]


def inverse(matrix, positive=False):
    """Return integer R,d with matrix R=d I; check positive pivots for SPD.
    Fraction-free Gauss-Jordan. Chosen examples need no pivoting.
    """
    n = len(matrix)
    block = [list(row) + [int(i == j) for j in range(n)]
             for i, row in enumerate(matrix)]
    old = 1
    for k in range(n):
        pivot = block[k][k]
        require(pivot > 0 if positive else pivot != 0)
        for i, row in enumerate(block):
            if i != k:
                q = row[k]
                block[i] = [(pivot*x - q*y) // old
                            for x, y in zip(row, block[k])]
                require(all(old*r == pivot*x - q*y
                            for r, x, y in zip(block[i], row, block[k])))
        old = pivot
    require(all(row[:n] == [old * int(i == j) for j in range(n)]
                for i, row in enumerate(block)))
    return [row[n:] for row in block], old


def projection_check():
    # Signed cross Gram and Gram of adjacent sums, both multiplied by D.
    A = [[sum(gram(ANCHOR[i + k], ANCHOR[j + l])
              for k, l in product(range(2), repeat=2))
          for j in range(8)] for i in range(8)]
    L = [[s*(gram(x, a) + gram(x, b))
          for a, b in zip(ANCHOR, ANCHOR[1:])] for x, s in zip(X, SIGN)]
    R, den = inverse(A, positive=True)
    for x, row in zip(X, L):
        defect = gram(x, x)*den - dot(row, [dot(r, row) for r in R])
        require(0 <= defect * MILLION**2 < DEFECT**2 * den * D)
    rows = (0, 2, 4, 6, 8, 10, 11, 13)
    B, determinant = inverse([L[i] for i in rows])
    c = [sum(r) for r in B]
    # g is the combination of adjacent sums with coefficients D c / det.
    require(all(dot(row, c)*determinant >= determinant**2 for row in L))
    square = D*dot(c, [dot(r, c) for r in A])
    require(0 < square * MARGIN**2 < determinant**2 * MILLION**2)
    require((PRICE + MARGIN)**2 > DEFECT**2 + MARGIN**2)
    print("14: projected margin > 564, projection defect < 591, loss < 253")


def delete_check(G):
    # Uniform eight-site estimate using the first and last inverse columns.
    # R/den is the inverse of the integer matrix; Q = D*R/den.
    scale = 10**9
    count = 0
    for indices in combinations(range(14), 8):
        R, den = inverse(submatrix(G, indices), positive=True)
        lower = sum(isqrt(scale**2 * D * R[i][i] // den) for i in range(8))
        total = D * sum(abs(x) for row in R for x in row)
        gap = lower**2 - (scale**2 * total + den - 1) // den
        require(gap > 0)
        # |Q_07| / sqrt(Q_00 Q_77) <= numerator / denominator.
        numerator = abs(R[0][7])
        denominator = isqrt(R[0][0] * R[7][7])
        require(denominator > numerator)
        cost = DELETE * (lower + isqrt(gap))
        require(cost**2 * (denominator - numerator)
                > (MILLION * scale)**2 * (denominator + numerator))
        count += 1
    require(count == 3003)
    print("3003: eight-site single deletion < 636, for all signs")


def obstruction_check(G):
    # A, B are 4D times the Grams of pair means and signed half differences.
    A = [[sum(G[2*i+k][2*j+l] for k, l in product(range(2), repeat=2))
          for j in range(7)] for i in range(7)]
    B = [[sum((-1)**(i+j+k+l)*G[2*i+k][2*j+l]
              for k, l in product(range(2), repeat=2))
          for j in range(7)] for i in range(7)]
    count = 0
    require(D % MILLION**2 == 0)
    t_square = 4 * D * BLOCK**2 // MILLION**2
    for signs in product((1, -1), repeat=7):
        if signs[0] < 0:
            continue
        # Twice (1+k), twice (1+1/k) at k=2 or 1/2.
        a, b = (6, 3) if signs == SIGN[::2] else (3, 6)
        H = [[2*signs[i]*signs[j]*A[i][j] - a*B[i][j] - b*t_square
              for j in range(7)] for i in range(7)]
        for size in range(1, 8):
            for indices in combinations(range(7), size):
                R, den = inverse(submatrix(H, indices))
                require(any(sum(row)*den >= 0 for row in R))
                count += 1
    require(count == 8128)
    print("8128: seven-dimensional common-ray obstruction > 1400")


def derivative_check():
    # Bound the mixed derivative on the diagonal. The scalar kernel in z
    # decreases on [0,2] and increases on [2,infinity].
    n = 10
    tail = Fraction(3*(n+1), n*factorial(n))
    for k in range(16):
        value = tail
        for i, j in product(range(1, n+1), repeat=2):
            gap = abs(i-j)
            z = gap * Fraction(16 + k + int(gap >= 2), 16)
            value += (8*(4-3*z**2)
                      / ((4+z**2)**3 * factorial(i-1)*factorial(j-1)))
        require(value < Fraction(107, 100)**2)


def main():
    error = Fraction(N*N, D) + Fraction(4*(N+2), (N+1)*factorial(N+1))
    step = Fraction(1, 10**13)
    require(error < step**2)
    nodes = sorted(set(X + ANCHOR))
    require(all(1000 <= x <= 2000 for x in nodes))
    inverse([[gram(x, y) for y in nodes] for x in nodes], positive=True)
    print("Units: 1e-6. Positive rational Gram, nodes:", len(nodes))
    G = [[gram(x, y) for y in X] for x in X]
    projection_check()
    delete_check(G)
    obstruction_check(G)
    derivative_check()
    radius = Fraction(1, 20000)
    change = 2 * (step + Fraction(107, 100)*radius)
    require(Fraction(PRICE+DELETE, MILLION)+change < Fraction(997, MILLION))
    perturb = Fraction(8, 10**8)  # Full support before refining into extremes.
    require(Fraction(BLOCK, MILLION)-change-perturb > Fraction(1292, MILLION))
    require(Fraction(2*MARGIN, MILLION)-change > Fraction(1020, MILLION))
    print("Radius 1/20000: loss < 997; common-ray > 1292; joint peel > 1020")


if __name__ == "__main__":
    main()
