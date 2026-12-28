"""Unshifted gaps: residue pairing, zero-slope lift and finite rank checks.

Exact arithmetic with the standard library. The open-set argument (including
the real spectrum) is in ring-ladder-plain.md, not an extrapolation from ranks.
"""
from fractions import Fraction as Q
from math import comb, prod

from verify_ring_bridge_poles import elementary, polynomial, response, require


def mat(slopes, weight):
    return response([1], polynomial([-s for s in slopes]), weight)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def multiply(x, y):
    return [dot(row, y) for row in x]


def residue_data(slopes, weight):
    m = len(slopes)
    derivatives = [prod(x-y for y in slopes if y != x) for x in slopes]
    r = [Q(s**m, d) for s, d in zip(slopes, derivatives)]
    require(sum(r) == sum(slopes), "residue sum")
    moments = [dot(r, [s**j for s in slopes]) for j in range(weight)]
    coefficients = {}
    for blocks, c in elementary(weight):
        ij = blocks[0], blocks[-1]
        value = c*prod(moments[k] for k in blocks[1:-1])
        coefficients[ij] = coefficients.get(ij, 0) + value
    for (i, j), value in coefficients.items():
        require(coefficients.get((j, i), 0) == value, "symmetric kernel")

    def kernel(x, y):
        return sum(c*x**i*y**j for (i, j), c in coefficients.items())

    d = sum(c*moments[j] for (i, j), c in coefficients.items() if i == 0)
    slope = -sum(c*moments[j] for (i, j), c in coefficients.items() if i == 1)
    if weight == 3:
        require(slope == sum(s*s for s in slopes), "quadratic moment")
    if weight == 5:
        require(slope == sum(s**4 for s in slopes), "quartic moment")
    return derivatives, r, kernel, d, slope


def transform(slopes, derivatives, vect):
    # The input has one affine coordinate followed by numerator coefficients.
    return [vect[0]]+[Q(sum(c*s**j for j, c in enumerate(vect[:0:-1])), d)
                      for s, d in zip(slopes, derivatives)]


def check_residues(slopes, weight):
    m = len(slopes)
    a = sum(slopes)
    derivatives, r, h, d, _ = residue_data(slopes, weight)
    data = mat(slopes, weight)
    bigger = mat(slopes+[0], weight)
    bdual = [ri*(h(0, s)-d/a) for s, ri in zip(slopes, r)]
    eta = h(0, 0)-d/a
    require(sum(bdual) == 0, "dual vector")
    points = slopes+[0]
    expanded = [prod(x-y for y in points if x != y) for x in points]
    for j in range(1, m):
        v = [int(i == j) for i in range(m)]
        u = transform(slopes, derivatives, v)[1:]
        b = dot(u, [h(0, s) for s in slopes])
        low = []
        for s, ui, ri in zip(slopes, u, r):
            row = [h(s, y) for y in slopes]
            low.append((d-dot(r, row))*ui+ri*dot(u, row))
        require(sum(low) == 0 and transform(slopes, derivatives, multiply(data, v)) == [b]+low,
                ("residue formula", m, weight, j))
        require(multiply(bigger, v+[0]) == multiply(data, v)+[0], "old subspace")
    # The extra vector has residues (-r/a,1), not simply the constant numerator.
    # Its fraction is 1/x - (x^m/B-1)/a.
    bottom = polynomial([-s for s in slopes])
    extra = [0]+[bottom[i]+Q(bottom[i+1], a) for i in range(1, m)]+[bottom[m]]
    require(transform(points, expanded, extra) == [0]+[-ri/a for ri in r]+[1], "lift")
    require(transform(points, expanded, multiply(bigger, extra)) == [eta]+bdual+[0],
            ("dual extension", m, weight))


def check_base(s):
    slopes = [1, s]
    norm = Q(-1-s, s*s)
    a = s+1
    e, f = (mat(slopes, w) for w in (3, 5))
    z = e[0][1]/(e[1][1]*norm)
    beta = f[0][1]-e[0][1]*f[1][1]/e[1][1]
    gamma, tangent = [], []
    for w, data in ((3, e), (5, f)):
        _, _, h, d, c = residue_data(slopes, w)
        gamma.append(h(0, 0)-d/a-2*data[0][1]*z+data[1][1]*z*z*norm)
        tangent.append(c)
    obstruction = gamma[1]-gamma[0]*tangent[1]/tangent[0]
    if s == 7:
        require((beta, z, gamma, tangent, obstruction) ==
                (772, Q(-7, 4), [-79, -7704], [50, 2402], Q(-97721, 25)), "seed seven")
        require(tangent[0]**2 > 4*a*e[1][1] and 2*tangent[0] < 2*a*a, "seed signs")
    else:
        require((beta, gamma, tangent, obstruction) ==
                (27, [-4, -24], [5, 17], Q(-52, 5)), "seed two")
    print("PASS: seed", slopes, "beta", beta, "new coordinate limit", obstruction)


P = 1000003


def reduce_matrix(a):
    return [[x.numerator*pow(x.denominator, -1, P) % P for x in row] for row in a]


def product_mod(x, y):
    return [[dot(row, col) % P for col in zip(*y)] for row in x]


def full(rows):
    pivots = {}
    for v in rows:
        v = v[:]
        for j in range(len(v)):
            if not v[j] % P:
                continue
            if j not in pivots:
                inv = pow(v[j], -1, P)
                pivots[j] = [t*inv % P for t in v]
                break
            v = [(x-v[j]*y) % P for x, y in zip(v, pivots[j])]
    return len(pivots) == len(rows)


def lower(x):
    return [row[1:] for row in x[1:]]


def finite_ranks(slopes):
    m, n = len(slopes), len(slopes)-1
    e, f = [reduce_matrix(mat(slopes, w)) for w in (3, 5)]
    rows = []
    for j in range(n*n):
        left, right = product_mod(e, f), product_mod(f, e)
        f = [[(x-y) % P for x, y in zip(a, b)] for a, b in zip(left, right)]
        rows.append([v for row in f for v in row[1:]])
    require(full(rows), ("adjoint orbit", m))
    k = lower(e)
    powers = [[[int(i == j) for j in range(n)] for i in range(n)]]
    for _ in range(n-1):
        powers.append(product_mod(powers[-1], k))
    require(full([[row[-1] for row in power] for power in powers]), ("cyclic", m))
    # K_ij is homogeneous of degree 3+i-j, at most m+1. Differentiate
    # via the degree-(m+1) Lagrange interpolant at shifts 0,1,...,m+1.
    jac = []
    for j in range(1, m):
        derivative = [[0]*n for _ in range(n)]
        for h in range(1, m+2):
            moved = slopes[:]
            moved[j] += h
            alt = lower(reduce_matrix(mat(moved, 3)))
            factor = (-1)**(h-1)*comb(m+1, h)*pow(h, -1, P)
            for i in range(n):
                for l in range(n):
                    derivative[i][l] += factor*(alt[i][l]-k[i][l])
        jac.append([sum(dot(row, col) for row, col in zip(power, zip(*derivative))) % P
                    for power in powers])
    require(full(jac), ("trace Jacobian", m))
    print("PASS: m =", m, "; adjoint, cyclic, Jacobian ranks:", n*n, n, n)


if __name__ == "__main__":
    check_base(2)
    check_base(7)
    for count in range(2, 9):
        example = [1, 7]+[Q(1, 2**j) for j in range(1, count-1)]
        for weight in (3, 5):
            check_residues(example, weight)
        finite_ranks(example)
