"""Rational verification of six.md: block tests, Taylor signs and inertia.
Run from the repository root: python -B kempe/observability/six.py
"""
from fractions import Fraction as F
from itertools import product as tuples

if __package__:
    from .power import product, subtract, evaluate
    from .tree import inertia
else:
    from power import product, subtract, evaluate
    from tree import inertia


SIX = (
    [0, 1, 0, F(3, 8), 0, -F(13, 6)],
    [0, 0, 1, 0, F(7, 4), 0, -F(133, 192)],
    [0, 0, 1, 0, F(11, 4), 0, F(539, 192)],
)
SEVEN = (
    [0, 1, 0, -F(11, 12), 0, F(13, 24)],
    [0, 0, 1, 0, -F(5, 6), 0, F(37, 144)],
    [0, 0, 1, 0, F(1, 6), 0, -F(203, 144)],
    [0, 1, 0, -F(25, 132), 0, -F(337, 264)],
)
K = F(14, 11)
L = 2*(K-1)
G = K*(2-K)
RADIUS = F(1, 16)


def direct_sum(*blocks):
    size = sum(map(len, blocks))
    matrix = [[0]*size for _ in range(size)]
    start = 0
    for block in blocks:
        for i, row in enumerate(block):
            matrix[start+i][start:start+len(row)] = row
        start += len(block)
    return matrix


def six(x, y, z):
    return direct_sum([[y-1, x], [x, -y]], [[1, x], [x, 2*y-z]],
                      [[1-4*y+2*z, x], [x, z]])


def seven(x, y, z, v):
    return direct_sum([[y-1, x], [x, -y]],
                      [[1, x, 0, x, 1-K*y],
                       [x, F(1, 2), 0, 0, 0],
                       [0, 0, 1/G, 0, z],
                       [x, 0, 0, z, v],
                       [1-K*y, 0, z, v, 1-L*z]])


def check_elimination():
    """Compare closed formulas with a pivoting routine on the original matrices."""
    values = [F(j, 16) for j in (-1, 0, 1)]
    for x, y, z in tuples(values, repeat=3):
        p = 1-2*x*x
        q = 1-4*y+2*z
        first = x*x/(1-y)-y
        for v in [F(0), x, F(1, 9)]:
            f = 1-L*z-G*z*z-(1-K*y)**2/p
            cross = v-x*(1-K*y)/p
            reduced = direct_sum([[-1]], [[1]], [[F(1, 2)]], [[1/G]],
                                 [[first]], [[z-x*x/p, cross], [cross, f]])
            assert inertia(seven(x, y, z, v)) == inertia(reduced)
        reduced = direct_sum([[-1]], [[1]], [[q]], [[first]],
                             [[2*y-z-x*x]], [[z-x*x/q]])
        assert inertia(six(x, y, z)) == inertia(reduced)
    print("108 exact inertia comparisons with the Schur tests.")


def leading(poly):
    return next((i, c) for i, c in enumerate(poly) if c)


def positive(poly, order, coefficient):
    assert leading(poly) == (order, coefficient)
    tail = sum(abs(c)*RADIUS**(i-order) for i, c in enumerate(poly) if i > order)
    assert not order % 2 and tail < coefficient
    upper = 1 + (tail*10**6)//coefficient
    assert upper <= 911000
    print(f"  order {order}, coefficient {coefficient}, remainder/lead < {upper}/1000000")


def check_polynomials():
    """Use positive denominators near zero. All coefficient comparisons are exact."""
    assert (L, G) == (F(6, 11), F(112, 121))
    assert max(2/(2*K), 1/L)*G == F(56, 33) < 2
    # Exact identities with b as the variable and x^2=b-b^2.
    b = [0, 1]
    s = [0, 1, -1]
    p = subtract([1], product([2], s))
    assert subtract(product(subtract(product([2], b), s), p), s) == [0]*4+[2]
    tail = subtract(subtract(product(p, p), product([L], product(s, p))),
                    product([G], product(s, s)))
    f0 = subtract(tail, product(p, product([1, -K], [1, -K])))
    assert f0 == [0]*4+[G]

    print("Six: three positive numerators.")
    x, y, z = SIX
    xx = product(x, x)
    middle = subtract(product([2], y), z)
    q = subtract([1], product([2], middle))
    positive(subtract([1], y), 0, 1)
    positive(q, 0, 1)
    positive(subtract(xx, product(y, subtract([1], y))), 8, F(5, 96))
    positive(subtract(middle, xx), 8, F(13, 8))
    positive(subtract(product(q, z), xx), 8, F(13, 48))

    print("Seven: positive pivots, diagonal gaps and determinant.")
    x, y, z, v = SEVEN
    xx = product(x, x)
    p = subtract([1], product([2], xx))
    col = subtract([1], product([K], y))
    bottom = subtract(subtract([1], product([L], z)), product([G], product(z, z)))
    low = subtract(product(p, z), xx)
    high = subtract(product(p, bottom), product(col, col))
    cross = subtract(product(p, v), product(x, col))
    det = subtract(product(low, high), product(cross, cross))
    positive(subtract([1], y), 0, 1)
    positive(p, 0, 1)
    positive(subtract(xx, product(y, subtract([1], y))), 8, F(31, 144))
    positive(low, 8, F(83, 144))
    positive(high, 8, F(551, 8712))
    assert leading(cross) == (9, -F(1687, 594))
    positive(det, 16, F(45733, 1254528))
    print("Both arcs strictly improve on 0 < |t| <= 1/16.")


def check_arcs():
    for matrix, arc, n in ((six, SIX, 6), (seven, SEVEN, 7)):
        assert inertia(matrix(*([0]*len(arc)))) == (1, 3, n-4)
        for exponent in (3, 4, 5, 8, 12, 20):
            for sign in (-1, 1):
                t = F(sign, 2**exponent)
                full = inertia(matrix(*(evaluate(poly, t) for poly in arc)))
                cut = inertia(matrix(*(evaluate(poly[:6], t) for poly in arc)))
                if exponent >= 4:
                    assert full == (1, 0, n-1) and cut[0] >= 2
                if n == 7 and exponent == 3:
                    assert full[0] >= 2
                if exponent in (3, 4):
                    print(f"  n={n}, t={t}: degree 6 {full}, degree 5 cut {cut}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not disable assertions.")
    check_elimination()
    check_polynomials()
    check_arcs()
