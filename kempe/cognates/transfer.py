"""Optical transfer of the endpoint-graph method. Python 3.11+, standard library.

All mask-rank tests are exact. The last reconstruction uses Decimal for a
noiseless illustration, not as a certificate. See transfer.md for proofs.
"""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations, permutations
from math import isqrt, prod
from random import Random


def scan_count(sizes):
    """Number of distinct fixed phase masks for known diagonal powers."""
    internal = [n * (n - 1) for n in sizes]
    return max([sum(internal) // 2] + internal +
               [2*a*b for a, b in combinations(sizes, 2)])


def rank(matrix):
    basis = {}
    for row in matrix:
        row = list(map(F, row))
        for j in range(len(row)):
            z = row[j]
            if not z:
                continue
            if j not in basis:
                basis[j] = [v/z for v in row]
                break
            row = [x-z*y for x, y in zip(row, basis[j])]
    return len(basis)


def unit_circle(k):
    return F(1-k*k, 1+k*k), F(2*k, 1+k*k)


def phase_pair(a, b):
    """Coefficients of Re(C_ij), Im(C_ij) in Re(z_i * conj(z_j) * C_ij)."""
    x, y = a
    u, v = b
    return x*u + y*v, x*v - y*u


def phase_witness(sizes):
    # Independent, rational, exactly testable unit-circle points.
    rng = Random(18780609)
    masks = [[[unit_circle(rng.randrange(-5000, 5001)) for _ in range(s)]
              for s in sizes] for _ in range(scan_count(sizes))]
    for i, j in combinations(range(len(sizes)), 2):
        matrix = [[v for a in m[i] for b in m[j] for v in phase_pair(a, b)]
                  for m in masks]
        assert rank(matrix) == 2*sizes[i]*sizes[j]
    inside = [[v * (1 if b == 0 else F(i, len(sizes)))
               for i, group in enumerate(m)
               for x, y in combinations(group, 2)
               for v in phase_pair(x, y)]
              for m in masks for b in (0, 1)]
    assert rank(inside) == sum(s*(s-1) for s in sizes)
    print("multiplicities", sizes, "minimum fixed phase masks:", len(masks))


SLOPES = (-3, -1, 1, 3)  # divide by four
PAIRS = list(combinations(range(4), 2))
CONTROL = (-5, -3, -1, 1, 3, 4)  # divide by five


def determinant_bounds(points):
    """Enclose det of sqrt((1+a_i*x)(1+a_j*x)) by its 720 signed terms."""
    scale = 10**18
    rows = [[isqrt((20+SLOPES[i]*t)*(20+SLOPES[j]*t)*scale**2)
             for i, j in PAIRS] for t in points]
    low = high = 0
    for perm in permutations(range(6)):
        odd = sum(i > j for i, j in combinations(perm, 2)) % 2
        values = [row[k] for row, k in zip(rows, perm)]
        a, b = prod(values), prod(x+1 for x in values)
        low += -b if odd else a
        high += -a if odd else b
    return F(low, (20*scale)**6), F(high, (20*scale)**6)


def solve(matrix, rhs):
    rows = [row + [result] for row, result in zip(matrix, rhs)]
    for i in range(len(rows)):
        j = max(range(i, len(rows)), key=lambda k: abs(rows[k][i]))
        rows[i], rows[j] = rows[j], rows[i]
        pivot = rows[i][i]
        rows[i] = [x/pivot for x in rows[i]]
        for k in range(len(rows)):
            if k != i:
                mult = rows[k][i]
                rows[k] = [a - mult*b for a, b in zip(rows[k], rows[i])]
    return [row[-1] for row in rows]


def reconstruct():
    lower, upper = determinant_bounds(CONTROL)
    assert F(-3754, 10**14) < lower <= upper < F(-3753, 10**14)
    print("four modes: determinant interval inside (-3.754,-3.753) x 1e-11")
    with localcontext() as ctx:
        ctx.prec = 65
        unit = Decimal(1)
        # Diagonal = 1; each |C_ij| <= 3/100; strict diagonal dominance.
        coherence = [(Decimal(i+1)/200, Decimal(j+1)/200) for i, j in PAIRS]
        masks = [[(unit, 0)] * 4,
                 [(unit, 0), (unit/(2*unit).sqrt(), unit/(2*unit).sqrt()),
                  (0, unit), (-unit/(2*unit).sqrt(), unit/(2*unit).sqrt())]]
        matrix, rhs = [], []
        for mask in masks:
            for t in CONTROL:
                powers = [unit + Decimal(m*t)/20 for m in SLOPES]
                gains = [p.sqrt() for p in powers]
                power, row = sum(powers), []
                for k, (i, j) in enumerate(PAIRS):
                    h = gains[i]*gains[j]
                    a, b = phase_pair(mask[i], mask[j])
                    c, d = coherence[k]
                    power += 2*h*(a*c + b*d)
                    row.extend([h*a, h*b])
                matrix.append(row)
                rhs.append((power - sum(powers))/2)
        got = solve(matrix, rhs)
        error = max(abs(u-v) for u, v in zip(got, sum(map(list, coherence), [])))
        assert error < Decimal("1e-50")
        print("noiseless Decimal reconstruction, 12 unknowns, maximum error:", error)


def orthogonal_witness(n, p):
    labels = [((i-j) % p, (i*i-j*j) % p) for i in range(n) for j in range(n) if i != j]
    assert (0, 0) not in labels and len(set(labels)) == n*(n-1)
    print(f"{n} modes: {len(labels)} distinct ordered differences on {p*p} masks")


def double_flip(n, base_weight):
    """Construct actual masks, remove the intercept and certify the full spectrum."""
    pairs = list(combinations(range(n), 2))
    m = len(pairs)
    rows = []
    for flipped in [()] + pairs:
        signs = [-1 if i in flipped else 1 for i in range(n)]
        rows.append([signs[i]*signs[j] for i, j in pairs])
    # Integer row weights: base_weight for the all-positive mask, the rest equal.
    weights = [base_weight.numerator*m] + [base_weight.denominator-base_weight.numerator]*m
    total = sum(weights)
    cols = list(zip(*rows))
    sums = [sum(x*w for x, w in zip(a, weights)) for a in cols]
    covariance = [[F(total*sum(x*y*w for x, y, w in zip(a, b, weights))-sums[i]*sums[j],
                     total**2) for j, b in enumerate(cols)] for i, a in enumerate(cols)]
    w = base_weight
    predicted = [(w*(1-w)*16*(n-2)**2/m, 1),
                 ((1-w)*4*(n-4)**2/m, n-1),
                 ((1-w)*16/m, m-n)]
    spectrum = {}
    for eigenvalue, multiplicity in predicted:
        if multiplicity:
            spectrum[eigenvalue] = spectrum.get(eigenvalue, 0) + multiplicity
    # Count true eigenvectors of each candidate value, independent of the line-graph argument.
    assert sum(spectrum.values()) == m
    for value, count in spectrum.items():
        shifted = [[v - (value if i == j else 0) for j, v in enumerate(row)]
                   for i, row in enumerate(covariance)]
        assert m-rank(shifted) == count
    return min(spectrum)


def nine_arm_witness():
    """Compare three designs on exactly the same physical nine-arm grid."""
    if __package__:
        from . import finite
    else:
        import finite
    settings = [(s, x) for s in finite.FLIPS for x in finite.BASE_POINTS
                if s == 0 or x != 53]
    matrix = [finite.row(s, x) for s, x in settings]
    inverse, denominator = finite.inverse_numerator(matrix)
    center = 53
    q = [(center-a*a)*(b*b-center) for a, b in finite.ARMS]
    scales2 = [4*q[i]*q[j] for i, j in combinations(range(9), 2)]
    signs = [1 if v >= 0 else -1 for v in inverse[10]]
    u = [sum(a*b for a, b in zip(row, signs)) for row in inverse]
    assert all(sum(a*b for a, b in zip(row, u)) == denominator*s
               for row, s in zip(matrix, signs))
    numerator2 = (abs(denominator)+2*sum(map(abs, u[1:])))**2
    denominator2 = finite.SCALE**2 * sum(s*t*t for s, t in zip(scales2, u[1:]))
    assert numerator2*10**28 < 1045**2 * denominator2
    print("37 poses: normalized worst response <=", (numerator2/denominator2)**.5)

    assert double_flip(3, F(1, 4)) == 1
    assert double_flip(4, F(1, 7)) == 0
    assert double_flip(5, F(1, 11)) == F(4, 11)
    assert double_flip(6, F(1, 16)) == 1
    equal = double_flip(9, F(1, 37))
    optimized = double_flip(9, F(1, 49))
    assert equal == F(16, 37) and optimized == F(64, 147)
    assert equal * denominator2 > (60_000_000_000**2) * numerator2
    print(f"37 poses at x=53: uniform gain^2={equal}, optimized gain^2={optimized}; "
          "improvement > 60 billion under uniform weights.")

    # Generate masks and verify all 37 columns, including the intercept, directly.
    labels = [0, 1, 2, 4, 8, 16, 32, 15, 51]
    rows = []
    for t in range(64):
        mask = [(-1)**((t & a).bit_count()) for a in labels]
        rows.append([1] + [x*y for x, y in combinations(mask, 2)])
    cols = list(zip(*rows))
    assert all(sum(x*y for x, y in zip(a, b)) == 64 * (i == j)
               for i, a in enumerate(cols) for j, b in enumerate(cols))
    print("64 poses at x=53: all 1369 centered Gram entries verified, gain = 1.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not disable assertions.")
    for sizes in ([1]*4, [2, 1, 1], [2, 2], [4], [4, 1], [2]*10):
        phase_witness(sizes)
    reconstruct()
    orthogonal_witness(16, 17)
    print("16 modes, two phase masks, slope <=1/2: RMS gain upper bound", 4 * 2**-60)
    nine_arm_witness()
