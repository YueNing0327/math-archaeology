"""Rational certificates for pinch.md. No external libraries or floating point.

Run: python -B kempe/curve-rank/pinch.py
Coordinates of near roots are in u=t/h. The far root is t=2.
"""
from fractions import Fraction as F
from itertools import combinations
from math import prod


DELTA = F(1, 1000)
SCALE = 10**60


def isolate(centers, root):
    """Bracket the corresponding root of z(u)-DELTA on a fixed rational grid."""
    def sign(index):
        numerator = (DELTA.denominator * prod(index-SCALE*r for r in centers)
                     - DELTA.numerator * SCALE**len(centers))
        return (numerator > 0) - (numerator < 0)

    left = root*SCALE - SCALE//100
    right = root*SCALE + SCALE//100
    initial = sign(left)
    assert initial*sign(right) < 0
    while right-left > 1:
        middle = (left+right)//2
        test = sign(middle)
        if not test:
            left = right = middle
        elif test == initial:
            left = middle
        else:
            right = middle
    return F(left, SCALE), F(right, SCALE)


def gap_certificate(centers, brackets):
    """Enumerate all balanced choices up to complement, excluding the far root."""
    m = len(centers)
    target = sum(centers)
    intervals = [(0, 0)] + [(x, x) for x in centers] + brackets
    red = frozenset(range(1, m+1)) | {0}
    blue = frozenset(range(m+1, 2*m+1)) | {0}
    choices = {}
    for subset in combinations(range(2*m+1), m+1):
        lower = sum(intervals[j][0] for j in subset)-target
        upper = sum(intervals[j][1] for j in subset)-target
        # Viete gives exact zero for these two, not just an interval containing it.
        if frozenset(subset) in (red, blue):
            assert lower <= 0 <= upper
            continue
        assert upper < 0 or lower > 0
        choices[frozenset(subset)] = (min(abs(lower), abs(upper)), max(abs(lower), abs(upper)))
    lower = min(lo for lo, hi in choices.values())
    upper = min(hi for lo, hi in choices.values())
    minimizers = {subset for subset, (lo, hi) in choices.items() if lo <= upper}
    return lower, upper, minimizers, max(hi for lo, hi in choices.values())


def coarse_decimal(lower, upper, digits=6):
    """An outward enclosure with integer mantissas."""
    exponent = 0
    while lower * 10**exponent < 10**(digits-1):
        exponent += 1
    scale = 10**exponent
    lo, hi = int(lower*scale), -((-upper*scale)//1)
    assert 0 < lo <= lower*scale <= upper*scale <= hi
    return f"[{lo}, {hi}] * 10^-{exponent}"


def arc_certificate(centers, brackets, limit):
    """The wraparound arc is negative since the leading coefficient is -1."""
    points = [(0, 0, (1, 1, 1)), (2/limit, 2/limit, (0, 0, 0))]
    for i, (x, (a, b)) in enumerate(zip(centers, brackets)):
        # Initial, intermediate (only negative pair exchanged), final colors.
        points.extend([(x, x, (1, int(i != 0), 0)), (a, b, (0, int(i == 0), 1))])
    points.sort()
    assert all(left[1] < right[0] for left, right in zip(points, points[1:]))
    assert points[2][0] == 0 and points[-1][0] == 2/limit
    labels = []
    for colors in zip(*(row[2] for row in points)):
        assert 2*sum(colors) == len(colors)
        boundaries = {i for i, x in enumerate(colors) if x != colors[(i+1) % len(colors)]}
        labels.append(tuple({i for i in boundaries if i % 2 == parity} for parity in (0, 1)))
    (u0, v0), (u1, v1), (u2, v2) = labels
    assert len(u0 ^ u2) == len(v0 ^ v2) == 2
    assert u0 == u1 != u2 and v0 != v1 == v2


def product(a, b):
    result = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i+j] += x*y
    return result


def gram(a, b):
    """Return the coefficient matrix of minus the symmetrized outer product."""
    n = len(a)
    assert len(b) == n
    return [[-(a[i]*b[j] + a[j]*b[i])*F(1, 2) for j in range(n)] for i in range(n)]


def check_matrices(centers, delta, limit):
    """Polynomial identities in h are checked at more points than their degrees."""
    m = len(centers)
    d = m+1
    # Matrix entries have degree <= 2m in h, squared distances <= 4m.
    for k in range(1, 4*m+2):
        h = limit/k
        Z = [1]
        for x in centers:
            Z = product(Z, [-x*h, 1])
        W = Z[:]
        W[0] -= delta*h**m
        target = product([0, 2, -1], product(Z, W))
        matrices = []
        for red, blue in ((Z, W), (W, Z)):
            H = gram([0]+red, product([-2, 1], blue))
            # Rank <= 2 by construction, rank >= 2 by this nonzero minor.
            assert H[0][0] == 0 and H[0][d] != 0
            assert H[m][m] == -h*sum(centers)*(2+h*sum(centers))
            assert target == [sum(row[j-i] for i, row in enumerate(H) if 0 <= j-i <= d)
                              for j in range(2*d+1)]
            matrices.append(H)
        difference = [[y-x for x, y in zip(row0, row1)] for row0, row1 in zip(*matrices)]
        # Difference = 2 delta h^m ((t Z) odot 1 - t odot Z).
        one, t = [1]+[0]*d, [0, 1]+[0]*m
        part1, part2 = gram(one, [0]+Z), gram(t, Z+[0])
        factor = 2*delta*h**m
        assert difference == [[factor*(y-x) for x, y in zip(a, b)]
                              for a, b in zip(part1, part2)]
        squared = sum(entry**2 for row in difference for entry in row)
        assert squared == factor**2*(sum(c*c for c in Z[1:])+Z[1]**2*F(1, 2))
        if delta == 3:
            assert squared == 36*h**4
        else:
            assert factor**2 <= squared < (3*delta*h**m)**2


def verify(m):
    centers = [-1]+[4**i for i in range(1, m)]
    brackets = [isolate(centers, x) for x in centers]
    # Disjoint brackets with opposite signs exhaust the m roots.
    derivatives = [prod(x-y for y in centers if y != x) for x in centers]
    assert sum(F(1, d) for d in derivatives) == 0
    small, large = [], []
    for x, (a, b), derivative in zip(centers, brackets, derivatives):
        assert (a-x)*derivative > 0 and (b-x)*derivative > 0
        small.append(min(abs(a-x), abs(b-x)))
        large.append(max(abs(a-x), abs(b-x)))
        assert F(99, 100)*DELTA <= small[-1]*abs(derivative)
        assert large[-1]*abs(derivative) <= F(100, 99)*DELTA
    assert sum(large) < DELTA
    for i in range(1, m-1):
        assert abs(F(derivatives[i+1], derivatives[i])) >= F(51, 20)
        assert small[i] > 2*large[i+1]
    lo, hi, minimizers, max_gap = gap_certificate(centers, brackets)
    assert minimizers == {frozenset(range(m)) | {2*m},
                          frozenset(range(m, 2*m)) | {0}}
    assert 0 < lo <= small[-1] and lo <= hi <= large[-1]
    # With x = red sum minus sum(centers) in u units, the two factors
    # have t^(d-1) coefficients -h*(sum(centers)+x), -2-h*(sum(centers)-x).
    # Thus change of H_mm = -h*x*(2-h*x), of magnitude >= h*lo for these h.
    limit = F(1, 10_000)
    assert limit*max_gap < 1
    arc_certificate(centers, brackets, limit)
    check_matrices(centers, DELTA, limit)
    print(f"m={m}: gap in {coarse_decimal(lo, hi)}; "
          "two zero sums, two nearest nonzero sums; arcs and chord verified.")


def sextic():
    centers = [-1, 1]
    brackets = [(-2, -2), (2, 2)]
    lo, hi, _, max_gap = gap_certificate(centers, brackets)
    assert (lo, hi, max_gap) == (1, 1, 3)
    limit = F(1, 3)
    arc_certificate(centers, brackets, limit)
    check_matrices(centers, F(3), limit)
    print("Sextic: gap=1, max gap=3, chord=6 h^2; both arc labels change.")


def sextic_bridge():
    """Work modulo b^2 = (sqrt(a)-|a-2|)^2 / 2, retaining both coefficients."""
    red_roots = {4: (-1, 0, 1), 2: (-1, 0, 2), 1: (-2, 0, 2)}
    roots = [F(j, 24) for j in range(24, 49)]
    nodes = {x*x: (x-abs(x*x-2))**2/2 for x in roots}
    nodes[F(2)] = F(1)  # The junction: b=1, even though sqrt(a) is irrational.
    # On either side the reduced Schur determinant has degree <= 8 in sqrt(a).
    assert min(sum(a < 2 for a in nodes), sum(a > 2 for a in nodes)) > 8
    for a, square in nodes.items():
        # K = X + bY, with the invertible principal block on indices 0,3.
        X = [[0, 4, 0, -a], [4, 0, a-5, 0], [0, a-5, 0, 1], [-a, 0, 1, 0]]
        Y = [[0, 0, 2, 0], [0, -4, 0, 1], [2, 0, -2, 0], [0, 1, 0, 0]]
        for matrix, expected in ((X, [0, 8, 0, -10, 0, 2, 0]), (Y, [0]*7)):
            assert [sum(row[k-i] for i, row in enumerate(matrix) if 0 <= k-i <= 3)
                    for k in range(7)] == expected

        def entry(i, j):
            # a times the Schur complement, as a constant plus b times a scalar.
            c, e = a*X[i][j], a*Y[i][j]
            for p, q in ((0, 3), (3, 0)):
                c += X[i][p]*X[q][j] + square*Y[i][p]*Y[q][j]
                e += X[i][p]*Y[q][j] + Y[i][p]*X[q][j]
            return c, e

        assert entry(1, 1) == (0, -4*(a-2))
        assert entry(2, 2) == (0, -2*(a-2))
        assert entry(1, 2) == entry(2, 1) == (-(a-1)*(4-a)+2*square, 0)
        assert entry(1, 1)[1]*entry(2, 2)[1]*square == entry(1, 2)[0]**2
        assert (entry(1, 2)[0] == 0) == (a in red_roots)
        if a in red_roots:
            b = int(a == 2)
            assert square == b*b
            red, blue = [1], [-2]
            for root in range(-2, 3):
                if root in red_roots[a]:
                    red = product(red, [-root, 1])
                else:
                    blue = product(blue, [-root, 1])
            # Pad the quadratic blue factor for its root at infinity.
            assert gram(red, blue+[0]) == [[x+b*y for x, y in zip(row_x, row_y)]
                                           for row_x, row_y in zip(X, Y)]
    print(f"Blown-up sextic bridge: {len(nodes)} nodes, three partitions, Schur identities.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    sextic()
    sextic_bridge()
    for size in range(2, 7):
        verify(size)
