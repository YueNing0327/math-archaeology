"""Nine-point certificates for the d=1 Hilbert model (standard Python 3.9+).

G(x,y) = sum_{n,m>=1} 4 / ((4+(nx-my)^2) n! m!).
At x_i=1+i/D, i=0,...,8, the original data are G(x_i,1). Swap values
at i=4 and i=5, leaving the multiset unchanged. Energy is squared norm.

Every number in a certificate is computed with integer or rational arithmetic.
Finite tests are not claims of nonexistence without a Hilbert norm budget.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial


def require(ok):
    if not ok:
        raise ArithmeticError("certificate failed")


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def matrix_times(matrix, values):
    return [dot(row, values) for row in matrix]


def show(label, lo, hi, digits):
    # Decimal endpoints always round outwards, including negative values.
    unit = 10**digits
    def fixed(n):
        x, y = divmod(abs(n), unit)
        fraction = f".{y:0{digits}d}" if digits else ""
        return ("-" if n < 0 else "") + str(x) + fraction
    require(lo <= hi)
    print(f"{label}: [{fixed(lo*unit//1)}, {fixed(-((-hi*unit)//1))}]")


def gram_bounds(spacing_denominator, nmax=34, scale=10**44):
    """L <= G <= L+err entrywise; the matrix inequality is handled below."""
    width = 4*spacing_denominator**2
    indices = range(1, nmax+1)
    factors = [factorial(i) for i in range(nmax+1)]
    def lower(i, j):
        x, y = spacing_denominator+i, spacing_denominator+j
        total = sum((width*scale) //
                    ((width + (n*x-m*y)**2) * factors[n]*factors[m])
                    for n in indices for m in indices)
        return Q(total, scale)
    # First neglected weight 1/(N+1)!, subsequent ratios <=1/(N+2).
    # Kernel <=1, two omitted strips, and sum 1/n! = e-1 < 2.
    tail = Q(nmax+2, (nmax+1)*factorial(nmax+1))
    err = Q(nmax**2, scale) + 4*tail
    return [[lower(i, j) for j in range(9)] for i in range(9)], err


def positive_inverse(matrix):
    """Rational Gauss-Jordan; positive leading pivots certify SPD."""
    n = len(matrix)
    require(all(matrix[i][j] == matrix[j][i] for i in range(n) for j in range(i)))
    rows = [row + [Q(int(i == j)) for j in range(n)] for i, row in enumerate(matrix)]
    for i in range(n):
        pivot = rows[i][i]
        require(pivot > 0)
        rows[i] = [x/pivot for x in rows[i]]
        for j in range(n):
            if j != i:
                a = rows[j][i]
                rows[j] = [x-a*y for x,y in zip(rows[j], rows[i])]
    return [row[n:] for row in rows]


def witness(lower, err, data, vector, noise=Q(0)):
    """For every data vector within noise in sup norm, return an energy bound."""
    mass = sum(map(abs, vector))
    signal = max(Q(0), abs(dot(vector, data)) - (err+noise)*mass)
    cost = dot(vector, matrix_times(lower, vector)) + err*mass**2
    require(cost > 0)
    return signal**2/cost


def energy_bounds(lower, err, data, subset):
    # G_sub >= C = L_sub - k err I, since |v^T(G-L)v| <= err ||v||_1^2.
    k = len(subset)
    part = [[lower[i][j] for j in subset] for i in subset]
    values = [data[i] for i in subset]
    inv = positive_inverse([[x-(k*err if i == j else 0) for j,x in enumerate(row)]
                            for i,row in enumerate(part)])
    vector = matrix_times(inv, values)
    # True y=values+u, ||u||_infty <=err. Expand y^T C^-1 y.
    upper = (dot(vector, values) + 2*err*sum(map(abs, vector))
             + err**2*sum(abs(x) for row in inv for x in row))
    lo = witness(part, err, values, vector)
    require(0 < lo <= upper)
    return lo, upper, vector


def run(spacing_denominator):
    lower, err = gram_bounds(spacing_denominator)
    original = lower[0]
    data = original.copy()
    data[4], data[5] = data[5], data[4]
    print(f"x_i=1+i/{spacing_denominator}, i=0,...,8; exchange indices 4 and 5")
    # Original values form the exact first Gram column, so the energy = G(1,1).
    show("original energy", original[0], original[0]+err, 12)
    shift = abs(data[4]-data[5])
    show("sup change", shift-err, shift+err, 12)
    print("maximum of minimum energy among all k-point subsets (after swap)")
    for k in range(1, 10):
        records = [energy_bounds(lower, err, data, group)
                   for group in combinations(range(9), k)]
        lo = max(r[0] for r in records)
        hi = max(r[1] for r in records)
        show(f"k={k}", lo, hi, 6 if hi < 10**6 else 1)
        if k == 2:
            require(hi < (4 if spacing_denominator == 8 else 3))
    show("nine-point energy ratio", lo/(original[0]+err), hi/original[0], 3)
    # A short integer vector suffices. It need not be an optimal direction.
    vector = records[0][2]
    peak = max(map(abs, vector))
    integers = [round(10**14*x/peak) for x in vector]
    difference = [(-1)**i * comb(8, i) for i in range(9)]
    for name,c in (("eighth difference", difference), ("integer witness", integers)):
        exact = witness(lower, err, data, c)
        robust = witness(lower, err, data, c, Q(1,1000))
        print(f"{name} {c}")
        print(f"  energy >= {exact//1}; with sup noise <= 0.001: >= {robust//1}")
        require(0 < robust <= exact <= hi)
    if spacing_denominator == 8:
        require(lo > 6173 and robust > 5790)
    else:
        require(shift+err < Q(6,1000) and lo > 43*10**12 and robust > 18*10**12)
    print()


if __name__ == "__main__":
    run(8)
    run(64)
    print("Finite tests only; no floating-point or unbounded-norm conclusion.")
