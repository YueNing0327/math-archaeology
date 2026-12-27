"""Exact coefficients and inertia for the nine-row example in nine.md."""
from fractions import Fraction as F

if __package__:
    from .power import product, subtract, evaluate
else:
    from power import product, subtract, evaluate


X = [0, 1, 0, F(3, 8), 0, F(-13, 6)]
Y = [0, 0, 1, 0, F(7, 4), 0, F(-133, 192)]
Z = [0, 0, 1, 0, F(11, 4), 0, F(539, 192)]


def check_leading_terms():
    # Clear denominators with constant term 1. For the first term use
    # x^2-y(1-y)=(b-y)(1-b-y), again a unit times the desired gap.
    xx = product(X, X)
    p = subtract([1], product([2], xx))
    col = subtract([1], product([F(3, 2)], Y))
    tail = subtract(subtract([1], Z), product([F(3, 4)], product(Z, Z)))
    numerators = (subtract(xx, product(Y, subtract([1], Y))),
                  subtract(product(p, Z), xx),
                  subtract(product(p, tail), product(col, col)))
    for poly, leading in zip(numerators, (5, 26, 31)):
        assert poly[:10] == [0]*8 + [F(leading, 96), 0]
    print("First nonzero terms: t^8 * (5, 26, 31) / 96.")


def blocks(x, y, z):
    a = 1-F(3, 2)*y
    return (
        [[y-1, x], [x, -y]],
        [[1, x, x], [x, F(1, 2), 0], [x, 0, z]],
        [[1, x, 0, a], [x, F(1, 2), 0, 0],
         [0, 0, F(4, 3), z], [a, 0, z, 1-z]],
    )


def inertia(x, y, z):
    pivots = []
    for matrix in blocks(x, y, z):
        reduced = [list(map(F, row)) for row in matrix]
        while len(reduced) > 1:
            p = reduced[0][0]
            assert p != 0
            pivots.append(p)
            reduced = [[row[j] - row[0]*reduced[0][j]/p
                        for j in range(1, len(reduced))] for row in reduced[1:]]
        pivots.append(reduced[0][0])
    return (sum(p < 0 for p in pivots), pivots.count(0), sum(p > 0 for p in pivots))


def main():
    check_leading_terms()
    assert inertia(0, 0, 0) == (1, 3, 5)
    for exponent in (2, 3, 4, 5, 6, 8, 12, 16):
        for sign in (-1, 1):
            t = F(sign, 2**exponent)
            full = inertia(*(evaluate(poly, t) for poly in (X, Y, Z)))
            short = inertia(*(evaluate(poly[:6], t) for poly in (X, Y, Z)))
            print(f"{str(t):>8}: degree 6 {full}; through degree 5 {short}")
            if exponent == 2:
                assert full == (2, 0, 7)
            else:
                assert full == (1, 0, 8) and short[0] >= 2


if __name__ == "__main__":
    main()
