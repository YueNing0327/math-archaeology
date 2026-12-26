"""Try to certify the symmetric disk motion +/-a -> +/-b, fixing the circle.

Usage: python -B solve_symmetric.py 1/5 2/5
Radii are exact fractions or finite decimal strings. Only the *proposal* uses
floating point. The same interval checker independently verifies every proposal.
An unsuccessful attempt does not imply that the extremal problem has no solution.
"""

import argparse
from fractions import Fraction
import math
import sys

sys.dont_write_bytecode = True
from verify_twopoint import certify


SOURCE_MODES = 10
TARGET_MODES = 4
SIMPSON_GRID = 1024
CERTIFICATE_GRID = 4096


def agm(value):
    x, y = 1.0, value
    for _ in range(16):
        x, y = (x+y)/2, math.sqrt(x*y)
    return x


def coordinates(radius):
    """Return half-width and angular coordinates and speeds at Simpson nodes."""
    r = float(radius)**2
    if not 0 < r < 1:
        raise ArithmeticError("radius outside floating-point proposal range")
    normalizer = agm(math.sqrt((1-r)*(1+r)))
    width = math.pi*normalizer/(4*agm(r))

    def speed(phi):
        return normalizer / math.sqrt((1-r)**2 + 4*r*math.sin(phi)**2)

    step = math.pi/(2*SIMPSON_GRID)
    angles = [0.0]
    rates = [speed(0.0)]
    for i in range(1, SIMPSON_GRID+1):
        rates.append(speed(i*step))
        angles.append(angles[-1] + step/6 * (
            rates[-2] + 4*speed((i-0.5)*step) + rates[-1]))
    return width, angles, rates


def largest_eigenvector(matrix):
    """Cyclic Jacobi rotations for a small real symmetric matrix."""
    size = len(matrix)
    basis = [[float(i == j) for j in range(size)] for i in range(size)]
    for _ in range(32):
        for p in range(size):
            for q in range(p+1, size):
                off = matrix[p][q]
                if abs(off) < 1e-18:
                    continue
                tau = (matrix[q][q] - matrix[p][p])/(2*off)
                tangent = math.copysign(1, tau)/(abs(tau)+math.hypot(1, tau))
                cosine = 1/math.hypot(1, tangent)
                sine = tangent*cosine
                matrix[p][p] -= tangent*off
                matrix[q][q] += tangent*off
                matrix[p][q] = matrix[q][p] = 0.0
                for k in range(size):
                    if k != p and k != q:
                        x, y = matrix[k][p], matrix[k][q]
                        matrix[p][k] = matrix[k][p] = cosine*x - sine*y
                        matrix[q][k] = matrix[k][q] = sine*x + cosine*y
                    x, y = basis[k][p], basis[k][q]
                    basis[k][p], basis[k][q] = cosine*x - sine*y, sine*x + cosine*y
    idx = max(range(size), key=lambda j: matrix[j][j])
    return [row[idx] for row in basis]


def weights(width, modes):
    return [width] + [j*math.tanh(2*j*width) for j in range(1, modes+1)]


def propose(a, b):
    """Optimize the truncated pullback energy quotient, with no parameter search.

    Target trace y(t)=u_0*t+sum u_j*sin(2jt).  The source trace y(h(t)) has
    linear coefficient v_0=u_0.  Its first ten sine coefficients v=F u follow
    by integration over one quadrant with t=t_a(phi), h(t)=t_b(phi).
    The two harmonic energies (divided by 4*pi) have diagonal weights W_A,W_B.
    The leading eigenvector of W_B^(-1/2) F^T W_A F W_B^(-1/2) gives a proposal,
    not a bound. The checker treats its printed decimals as exact rationals.
    """
    A, ta, rate = coordinates(a)
    B, tb, _ = coordinates(b)
    dimension = TARGET_MODES+1
    projection = [[0.0]*dimension for _ in range(SOURCE_MODES+1)]
    projection[0][0] = 1.0
    for i, (t, h) in enumerate(zip(ta, tb)):
        factor = 1 if i in (0, SIMPSON_GRID) else (4 if i % 2 else 2)
        # (4/pi) times the composite Simpson weights on [0, pi/2].
        measure = 2*factor*rate[i]/(3*SIMPSON_GRID)
        trace = [h-t] + [math.sin(2*j*h) for j in range(1, dimension)]
        for n in range(1, SOURCE_MODES+1):
            multiplier = measure*math.sin(2*n*t)
            for j in range(dimension):
                projection[n][j] += multiplier*trace[j]

    source_weights = weights(A, SOURCE_MODES)
    target_weights = weights(B, TARGET_MODES)
    indices = range(dimension)
    matrix = [[math.fsum(w*row[i]*row[j] for w, row in zip(source_weights, projection))
               / math.sqrt(target_weights[i]*target_weights[j])
               for j in indices] for i in indices]
    eigenvector = largest_eigenvector(matrix)
    target = [value/math.sqrt(w) for value, w in zip(eigenvector, target_weights)]
    if target[0] == 0:
        raise ArithmeticError("proposal cannot be normalized to period 2*pi")
    target = [x/target[0] for x in target]
    source = [math.fsum(row[j]*target[j] for j in indices) for row in projection]
    quotient = (math.fsum(w*x*x for x, w in zip(source, source_weights))
                / math.fsum(w*x*x for x, w in zip(target, target_weights)))
    return ([format(x, ".16g") for x in source[1:]],
            [format(x, ".16g") for x in target[1:]], format(quotient, ".16g"))


class RadiusParser(argparse.ArgumentParser):
    def error(self, message):
        self.exit(1, f"NO CERTIFICATE: {message}; need two radii with 0 < a < b < 1\n")


def main():
    parser = RadiusParser(description=__doc__)
    parser.add_argument("--boundary-floor", action="store_true",
                        help="also certify the minimum real derivative via the boundary")
    parser.add_argument("a", help="source radius, e.g. 1/5")
    parser.add_argument("b", help="target radius, e.g. 2/5")
    args = parser.parse_args()
    try:
        a, b = Fraction(args.a), Fraction(args.b)
        if not 0 < a < b < 1:
            raise ValueError("need 0 < a < b < 1")
        print(f"Fixed boundary: +/-{a} -> +/-{b}")
        source, target, kappa = propose(a, b)
        print("proposal kappa =", kappa)
        print("target u =", ", ".join(target))
        print("source v =", ", ".join(source))
        if not args.boundary_floor:
            print("derivative floor mode: coefficient sum (default)")
        certify(a, b, source, target, kappa, CERTIFICATE_GRID,
                boundary_floor=args.boundary_floor)
    except (ArithmeticError, ValueError) as exc:
        print("NO CERTIFICATE:", exc)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
