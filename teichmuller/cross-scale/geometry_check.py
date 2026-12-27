"""Exact checks for the two geometric triangle criteria in geometry.md."""

from fractions import Fraction as F
from math import comb


def bad_bernstein():
    powers = [196, 672] + [-169] * 13 + [923] + [169] * 14
    coefficients = [
        sum(F(powers[j] * comb(i, j), 196 * comb(29, j))
            for j in range(i + 1))
        for i in range(30)
    ]
    assert len(powers) == 30
    assert min(coefficients) == F(6, 203)
    assert (13 * 4) ** 14 < 15 * (15 * 3) ** 14
    return min(coefficients)


def major_cone(n=2048, m=256):
    assert n % 64 == 0 and m > 0
    base = n * m
    power = base ** 14
    den = 42 * n * power
    assert den % (3 * n**3) == den % (n**3 * m**2) == 0
    u, v = 3 * den // 64, 16 * den // 64
    worst = F(0)
    for i in range(n // 64, n):
        g = den // (3 * n**3) * (9 * (i + 1) * n**2 - 4 * i**3)
        u = max(u, g)
        scale = 2 * (den // (n**3 * m**2)) * i * (n - i - 1)
        for j in range(m):
            loss = 39 * (n - i) * (power - (base - (i + 1) * (j + 1))**14)
            rebate = scale * j * (i * m + (n - i - 1) * j)
            v = max(v, g + loss - rebate)
        assert v >= u
        if v >= 2 * u:
            ratio = F(n * v**2, 8 * i * den**2)
        else:
            ratio = F(n * (u**2 + (v-u)**2), 4 * i * den**2)
        assert ratio < 1, (n, m, i, float(ratio))
        worst = max(worst, ratio)
    return (n - n // 64) * m, 10**6 * worst.numerator // worst.denominator + 1


if __name__ == "__main__":
    print("minimum Bernstein coefficient:", bad_bernstein())
    count, bound = major_cone()
    print("rational rectangles:", count)
    print("ratio upper bound (in millionths):", bound)
