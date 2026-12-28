"""Exact independent checks of wing.md. Standard library, no floating point.

Run from the repository root: python -B kempe/curve-rank/wing.py
All coefficient lists are in ascending powers of t. Symmetric matrices are flat.
The final tests enclose actual samples, not implicit-function solutions.
"""
from fractions import Fraction as Q
from itertools import combinations


def add(x, *others):
    return [sum(v) for v in zip(x, *others, strict=True)]


def scale(c, x):
    return [c * v for v in x]


def sub(x, y):
    return add(x, scale(-1, y))


def mul(x, y):
    out = [0] * (len(x) + len(y) - 1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            out[i + j] += a * b
    return out


def times(x, *others):
    for y in others:
        x = mul(x, y)
    return x


def sym(x, y):
    assert len(x) == len(y) == 9
    return [Q(u * d + v * c, 2) for u, v in zip(x, y) for c, d in zip(x, y)]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def direction(z, v):
    zv = mul(z, v)
    return sub(sym(mul(z, z), mul(v, v)), sym(zv, zv))


def data(tau, a, b):
    A, B = (mul([1, i * tau], [1, (i + 1) * tau]) for i in (1, 3))
    plus, minus = ([0, (1 + sign * a) / 2, sign * b / 2] for sign in (1, -1))
    left, right = mul(B, plus), mul(A, minus)
    return A, B, plus, minus, mul(A, B), add(left, right), sub(left, right)


def axes(tau, a, b):
    *_, z, linear, other = data(tau, a, b)
    return direction(z, linear), direction(z, other)


def calibration(tau, a, b):
    """x, y^2 and Jacobian determinant, exactly at w=0."""
    x_axis, y_axis = axes(tau, a, b)
    norm = dot(x_axis, x_axis)
    x, radius = dot(x_axis, y_axis) / norm, dot(y_axis, y_axis) / norm
    rows = []
    for da, db in ((1, 0), (0, 1)):
        # Each axis is quadratic in (a,b); the symmetric difference is exact.
        plus, minus = axes(tau, a + da, b + db), axes(tau, a - da, b - db)
        dx, dy = (scale(Q(1, 2), sub(u, v)) for u, v in zip(plus, minus))
        dn = 2 * dot(x_axis, dx)
        slope = (dot(dx, y_axis) + dot(x_axis, dy) - x * dn) / norm
        rows.append((slope, (2 * dot(y_axis, dy) - radius * dn) / norm - 2 * x * slope))
    return x, radius - x * x, rows[0][0] * rows[1][1] - rows[1][0] * rows[0][1]


def split(A, B, target):
    """Solve B*u + A*v = target, deg u,v <= 2 and u(0)=v(0)=0."""
    assert target[0] == 0
    cols = [mul(P, q)[1:] for P in (B, A) for q in ([0, 1, 0], [0, 0, 1])]
    rows = [list(row) for row in zip(*cols, target[1:], strict=True)]
    for i in range(4):
        pivot = next(j for j in range(i, 4) if rows[j][i])
        rows[pivot], rows[i] = rows[i], rows[pivot]
        rows[i] = scale(Q(1) / rows[i][i], rows[i])
        for j in range(4):
            if j != i:
                rows[j] = sub(rows[j], scale(rows[j][i], rows[i]))
    u, v = ([0, rows[j][-1], rows[j + 1][-1]] for j in (0, 2))
    assert add(mul(B, u), mul(A, v)) == target
    return u, v


def jet_product(x, *others):
    """Multiplication of t-polynomials with Taylor coefficients through w^2."""
    for y in others:
        x = [add(*(mul(x[i], y[k - i]) for i in range(k + 1))) for k in range(3)]
    return x


def jet_check(A, B, plus, minus, z, linear, other, slopes):
    pairs = []
    for s in slopes:
        u, v = split(A, B, scale(s, linear))
        assert (u, v) == (scale(s, plus), scale(s, minus))
        u2, v2 = split(A, B, scale(-1, mul(u, v)))
        pairs.append(([A, u, u2], [B, v, v2]))
    blocks = [jet_product(*pair) for pair in pairs]
    for block, s in zip(blocks, slopes):
        assert block == [z, scale(s, linear), [0] * 5]
    red, blue = (jet_product(*(pair[j ^ (i >= 2)] for i, pair in enumerate(pairs)))
                 for j in (0, 1))
    base, complement = jet_product(blocks[0], blocks[3]), jet_product(blocks[1], blocks[2])
    assert jet_product(red, blue) == jet_product(base, complement)
    assert red[0] == blue[0] == base[0] == complement[0] == mul(z, z)
    assert red[1] == scale(-1, blue[1]) == mul(z, other)
    assert base[1] == complement[1] == [0] * 9

    def coefficient(x, y, k):
        return add(*(sym(x[i], y[k - i]) for i in range(k + 1)))

    for k in range(3):
        diff = sub(coefficient(red, blue, k), coefficient(base, complement, k))
        assert diff == (direction(z, other) if k == 2 else [0] * 81)


def isolate(block, center, tau, steps):
    """Bracket one lambda near center with block(-1/lambda) = 0."""
    def value(x):
        result = 0
        for c in block:
            result = result * (-x) + c
        return result  # x^4 * block(-1/x)

    low, high = center - tau / 4, center + tau / 4
    sign = value(low)
    assert low > 0 and sign * value(high) < 0
    for _ in range(steps):
        mid = (low + high) / 2
        test = value(mid)
        if test == 0:
            return mid, mid
        if sign * test < 0:
            high = mid
        else:
            low = mid
    return low, high


def finite_check(blocks, w, tau, r, axis, x_target, y2_target):
    def pairing(j):
        red = mul(blocks[0], blocks[j])
        blue = times(*(blocks[k] for k in range(1, 4) if k != j))
        assert mul(red, blue) == times(*blocks)
        return sym(red, blue)

    base = pairing(3)
    assert sub(pairing(1), base) == scale(w**2, axis)
    assert sub(pairing(2), base) == scale(r * w**2, axis)

    # Four sign changes per quartic, in the same four disjoint starting
    # intervals. Refine until even different quartics have disjoint brackets.
    roots = [(isolate(F, k * tau, tau, 448), (i >= 2) ^ (k >= 3))
             for i, F in enumerate(blocks) for k in range(1, 5)]
    assert all(b < c or d < a for ((a, b), _), ((c, d), _) in combinations(roots, 2))

    def bound(end):
        # Every lambda is positive, hence all coefficients and entries are
        # nondecreasing in the lambdas. Subtract the exact base only at the end.
        red, blue = (times(*([1, pair[end]] for pair, tag in roots if tag == color))
                     for color in (0, 1))
        delta = scale(1 / w**2, sub(sym(red, blue), base))
        return sub(delta, scale(x_target, axis))

    low, high = bound(0), bound(1)
    assert all(u <= v for u, v in zip(low, high))
    norm = dot(axis, axis)
    products = [(a * u, a * v) for a, u, v in zip(axis, low, high)]
    x_error = max(abs(sum(map(min, products))), abs(sum(map(max, products)))) / norm
    # ||D_scaled - x_target*axis||^2/norm = y^2 + (x - x_target)^2.
    lower = sum(max(u, -v, 0)**2 for u, v in zip(low, high)) / norm - x_error**2
    upper = sum(max(u**2, v**2) for u, v in zip(low, high)) / norm
    assert x_error < Q(1, 2**20)
    assert (1 - Q(1, 2**20)) * y2_target < lower <= upper < (1 + Q(1, 2**20)) * y2_target


def check(a, b, c):
    assert a > 0 and b > 0 and 0 < c < 1
    slopes = [(i + j * c) / 2 for i in (1, -1) for j in (1, -1)]
    x, y2, jac = calibration(Q(0), a, b)
    assert x == a**2 and y2 == Q(8, 3) * a**2 * b**2 + b**4
    assert jac == 2 * a * (Q(16, 3) * a**2 * b + 4 * b**3) > 0
    tau, w = Q(1, 2**48), Q(1, 2**192)
    assert calibration(tau, a, b)[2] > 0
    *_, z, linear, other = parameters = data(tau, a, b)
    jet_check(*parameters, slopes)
    blocks = [add(z, scale(w * s, linear)) for s in slopes]
    finite_check(blocks, w, tau, c**2, direction(z, linear), x, y2)
    print(f"a={a}, b={b}, sqrt(r)={c}: jets, Jacobian, 16 isolated roots, shape bounds OK")


if __name__ == "__main__":
    for case in ((1, 1, Q(1, 2)), (Q(3, 4), Q(1, 2**14), Q(1, 2**18)),
                 (8, Q(1, 2**12), 1 - Q(1, 2**18)), (Q(3, 4), 8, Q(9, 10))):
        check(*map(Q, case))
