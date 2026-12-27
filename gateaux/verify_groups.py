"""Rational certificates: signed deletion and tangent margins, I=[1,2], R=d=1.

Python 3.10+, standard library and two local proof helpers only.
No floating-point arithmetic or numerical search is needed to reproduce the bounds.
"""
from fractions import Fraction
from itertools import combinations
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_deletion import gram_bounds, sqroot
from verify_correlation import require, show

MICRO = 10**6
SCALE = 10**52
INV_SCALE = 10**20
COST_SCALE = 10**15

# Node numerators (denominator 10^6), signs, integer witness masses,
# costs for the alternating sign class (10^-6), target upper bound (10^-6).
CASES = [
    ("A", [1000000, 1087500, 1235000, 1380000, 1535000, 1692500,
           1847500, 1960000, 2000000],
     [1, -1, 1, -1, 1, -1, 1, -1, 1],
     [6849311574, 15883011432, 17448750065, 15087195924, 12883441594,
      11796078320, 10558696069, 7238065635, 2255449386],
     [660, 815, 510, 825, 825, 825, 775, 1, 1], 830),
    ("B", [1000000, 1091000, 1255134, 1408469, 1572821, 1574821,
           1746967, 1913422, 2000000],
     [1, -1, 1, -1, 1, 1, -1, 1, -1],
     [8937085391, 17630809845, 15820709873, 13458537148, 6091960051,
      6091960051, 11878906492, 13060885842, 7029145307],
     [200]*9, 834),
]
GRID = [1000000, 1090909, 1181818, 1272727, 1363636, 1454545,
        1545455, 1636364, 1727273, 1818182, 1909091, 2000000]


def dot(left, right):
    return sum(x*y for x, y in zip(left, right))


def adjugate_solve(matrix, rhs):
    """Fraction-free Gauss-Jordan: return positive determinant and adj(A) rhs.

    Each nonpivot row is updated from the old pivot row, divided by the
    preceding pivot. Exact division follows from the determinantal identity;
    at the end the left block is det(A) I. Positive pivots certify SPD.
    """
    n = len(matrix)
    require(len(rhs) == n and all(matrix[i][j] == matrix[j][i]
                                  for i in range(n) for j in range(i)))
    rows = [row[:] + b for row, b in zip(matrix, rhs)]
    last = 1
    for i in range(n):
        pivot_row = rows[i]
        pivot = pivot_row[i]
        require(pivot > 0)
        for j, row in enumerate(rows):
            if j == i:
                continue
            c = row[i]
            for k in range(i+1, len(row)):
                row[k], remainder = divmod(pivot*row[k]-c*pivot_row[k], last)
                require(remainder == 0)
        last = pivot
    return last, [row[n:] for row in rows]


def restrict(matrix, indices):
    return [[matrix[i][j] for j in indices] for i in indices]


def inverse(matrix):
    n = len(matrix)
    return adjugate_solve(matrix, [[int(i == j) for j in range(n)] for i in range(n)])


def integer_gram(nodes):
    n = len(nodes)
    require(nodes == sorted(set(nodes)) and MICRO <= nodes[0] <= nodes[-1] <= 2*MICRO)
    low, eta = gram_bounds(nodes)
    require(eta < Fraction(1, 10**48))
    a = [[int(x*SCALE) for x in row] for row in low]
    require(all(x*SCALE == y for row, cols in zip(low, a) for x, y in zip(row, cols)))
    det, adj = inverse(a)
    # ||G0^-1||_2 <= sigma for the full matrix, hence also every submatrix.
    sigma = Fraction(SCALE*max(sum(map(abs, row)) for row in adj), det)
    require(n*eta*sigma < 1)
    err = n*eta*sigma*sigma/(1-n*eta*sigma)
    require(0 < err < Fraction(1, INV_SCALE))
    return a


def positive_surd(a, b, rad):
    """Exact sign test for a+b sqrt(rad) > 0, rad positive."""
    if b == 0:
        return a > 0
    if b > 0:
        return a >= 0 or b*b*rad > a*a
    return a > 0 and a*a > b*b*rad


def two_deletions(h, v, u, t, verbose=False):
    """Check w.q <= sqrt(u q.H.q) for all nonnegative q with >=2 zeros.
    w=v+t1, t>0, so the strictly positive masses violate the full inequality.
    """
    require(t > 0)
    det, adj = inverse(h)
    q = [[Fraction(z, det) for z in row] for row in adj]
    w = [x+t for x in v]
    c = [dot(row, w) for row in q]
    E = dot(w, c)
    require(E > u)
    r = range(len(h))
    clean, blocked, empty = [], {}, []
    for i in r:
        ei = E-c[i]**2/q[i][i]
        if ei <= u:
            empty.append(i)
            continue
        z = [c[j]-c[i]*q[i][j]/q[i][i] for j in r]
        other = [j for j in r if j != i]
        if all(z[j] > 0 for j in other):
            if any(z[j]**2 < (ei-u)*(q[j][j]-q[i][j]**2/q[i][i]) for j in other):
                return False
            clean.append(i)
        else:
            blocked[i] = z
    if verbose:
        print("  two-deletion test (one-based): clean", [i+1 for i in clean],
              "blocked", [i+1 for i in blocked], "empty", [i+1 for i in empty])
    return all(any(z[j] < 0 for j in clean) for z in blocked.values())


def tangent_margins(matrix, signs, masses):
    """The same continuous target is tested at m=7,8."""
    n = len(signs)
    require(n == len(matrix) == len(masses) and min(masses) > 0)
    h = [[x*signs[i]*signs[j] for j, x in enumerate(row)]
         for i, row in enumerate(matrix)]
    v = [dot(row, masses) for row in h]
    u = dot(masses, v)
    base = isqrt(SCALE*u)
    # F0 >= 2e-6, F >= 1e-6, |a_i-a_i^0| < 3e-18 and norm error < 1e-24.
    require(u*10**12 >= 4*SCALE*sum(masses)**2)
    require(all(h[i][i] < 4*SCALE for i in range(n)))
    best_low = best_high = Fraction(10)
    winner = None
    seen = feasible = 0
    results = {}
    for size in range(1, min(n, 9)):
        for indices in combinations(range(n), size):
            seen += 1
            b = [v[i] for i in indices]
            det, rhs = adjugate_solve(restrict(h, indices), [[x, 1] for x in b])
            w, z = zip(*rhs)
            e = u*det - dot(w, b)
            g = sum(w)
            c = sum(z)
            require(e > 0 and c > 0)
            rad = g*g+c*e
            if not all(positive_surd(c*x-g*y, y, rad) for x, y in zip(w, z)):
                continue
            feasible += 1
            root = isqrt(rad)
            lo = Fraction(root-g, c*(base+1))
            hi = Fraction(root+1-g, c*base)
            if hi < best_high:
                best_high, winner = hi, indices
            best_low = min(best_low, lo)
        if size in (7, 8):
            padding = Fraction(4, 10**18)
            lower, upper = best_low-padding, best_high+padding
            require(winner is not None and 0 < lower <= upper < 4)
            show(f"  D-D_{size} ({feasible}/{seen} positive roots)", lower, upper, 13)
            print("    smallest upper endpoint at indices (one-based):",
                  tuple(i+1 for i in winner))
            results[size] = lower
            if size == n-2:
                require(two_deletions(h, v, u, best_low*base//1, verbose=True))
                require(not two_deletions(h, v, u, best_high*(base+1)//1 + 1))
    return results


class Bounds:
    """Certified integer enclosures for components of G_J^-1."""
    def __init__(self, submatrix):
        det, z = inverse(submatrix)
        r = range(len(z))
        mid = [[(x*SCALE*INV_SCALE)//det for x in row] for row in z]
        self.diag = [isqrt((mid[i][i]-1)*INV_SCALE) for i in r]
        self.absmax = [[abs(x)+2 for x in row] for row in mid]
        self.rho = min(Fraction(self.absmax[i][j]*INV_SCALE, self.diag[i]*self.diag[j])
                       for i in r for j in range(i))
        # Every adjacent entry is strictly negative. If two adjacent signs
        # coincide, the signed minimal correlation is at most self.negative.
        self.negative = max(Fraction((mid[i][i-1]+2)*INV_SCALE,
                                     (self.diag[i]+4)*(self.diag[i-1]+4))
                            for i in r if i)
        require(-1 < self.negative < 0 <= self.rho < 1)
        require(all((d+4)**2 >= (mid[i][i]+2)*INV_SCALE
                    for i, d in enumerate(self.diag)))
        self.n = len(z)

    def cost(self, weights, nonalternating=False):
        """Upper bound on signed one-deletion error divided by weighted mass."""
        require(len(weights) == self.n and min(weights) > 0)
        L = dot(self.diag, weights)
        C = dot(weights, [dot(row, weights) for row in self.absmax])*INV_SCALE
        require(L*L > C)
        rho = self.negative if nonalternating else self.rho
        h = sqroot((1+rho)/(1-rho), True)
        return h*INV_SCALE/(L+isqrt(L*L-C))

    def unit(self):
        values = [self.cost([1]*self.n, flag) for flag in (False, True)]
        return tuple(-((-v*COST_SCALE)//1) for v in values)


def nine_point_test(matrix, weights, T):
    all_indices = tuple(range(9))
    full = Bounds(matrix)
    uniform_a, uniform_b = full.unit()
    require(full.cost([T-x for x in weights])*MICRO < 1)
    residual_a = residual_b = 0
    for i in all_indices:
        indices = tuple(j for j in all_indices if j != i)
        side = Bounds(restrict(matrix, indices))
        alt, non = side.unit()
        interior = 0 < i < 8
        residual_a = max(residual_a, non if interior else alt)
        residual_b = max(residual_b, alt, non)
        require(side.cost([weights[j] for j in indices], interior)*MICRO < 1)
    cost_a = uniform_a+residual_a
    cost_b = uniform_b+residual_b
    require(cost_b*MICRO < T*COST_SCALE)
    print("  uniform-cost estimate before weighting (alternating/nonalternating):",
          cost_a, cost_b, "x 10^-15")
    print("  all-sign upper bound after weighting:", T, "x 10^-6")


def deletion_chain(matrix):
    n = len(matrix)
    layer = {idx: (0, 0) for idx in combinations(range(n), 7)}
    for k in range(8, n+1):
        current = {}
        for idx in combinations(range(n), k):
            u, v = Bounds(restrict(matrix, idx)).unit()
            prev = [layer[idx[:i]+idx[i+1:]] for i in range(k)]
            a = max(pair[0 if i in (0, k-1) else 1] for i, pair in enumerate(prev))
            b = max(max(pair) for pair in prev)
            current[idx] = (u+a, v+b)
        print(f"  size={k} subsets={len(current)} max upper (alt/non-alt):",
              *map(max, zip(*current.values())), "x 10^-15")
        layer = current
    high = max(map(max, layer.values()))
    require(high*1000 < COST_SCALE)
    return high


if __name__ == "__main__":
    for label, nodes, signs, masses, weights, T in CASES:
        print("Case", label, "nodes x 10^6:", nodes)
        print("  signs:", signs, " masses:", masses)
        matrix = integer_gram(nodes)
        margins = tangent_margins(matrix, signs, masses)
        require(margins[7]*10**8 > (53739 if label == "A" else 79228))
        nine_point_test(matrix, weights, T)
    print("Grid nodes x 10^6:", GRID)
    grid_bound = deletion_chain(integer_gram(GRID))
    print("Grid all-sign bound:", grid_bound, "x 10^-15 < 0.001")
    print("Only the tangent examples give continuum lower bounds; upper bounds are finite.")
