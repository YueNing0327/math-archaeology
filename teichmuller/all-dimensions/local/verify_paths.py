"""Exact constants and separate finite stress checks for paths.md (stdlib)."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial


def constants():
    # Bernstein coefficients after dividing the degree-ten difference by u.
    power_coefficients = [
        Q(3, 2 * j) - Q(41, 51) * (int(j <= 5) + Q(j == 5, 10))
        for j in range(1, 11)
    ]
    bernstein = [
        sum(power_coefficients[j] * Q(comb(i, j), comb(9, j))
            for j in range(i + 1))
        for i in range(10)
    ]
    assert min(bernstein) == Q(1129, 25704)
    # log(2) via 2*atanh(1/3), with an upper geometric tail.
    lower = 2 * sum(Q(1, (2*j+1) * 3**(2*j+1)) for j in range(3))
    upper = lower + 2 * Q(1, 7 * 3**7) / (1-Q(1, 9))
    assert Q(69, 100) < lower < upper < Q(7, 10)
    assert lower - Q(1, 2) > (1+upper)/10
    assert upper + Q(1, 6) < 1
    assert sum(Q(11, 4)**j / factorial(j) for j in range(6)) > 12
    assert Q(41, 15) <= 3 * Q(11, 12)
    print("Bernstein minimum:", min(bernstein))


def positive_derivative_check():
    """Uniform partitions: possible heights j/4, all upper limits r/4."""
    cases = 0
    for heights in product(range(5), repeat=4):
        extra = Q(0)
        for r in range(1, 5):
            active = [h for h in heights if h >= r]
            count = len(active)
            if count:
                extra += sum(max(0, Q(count, h)-1) for h in active) / Q(4*count)
            assert extra <= 1-Q(sum(heights), 16)
            cases += 1
    print("Positive derivative finite cases:", cases)


def layer_check():
    """Three rows, four cells. Rational c=0.693, d=1/6, p=5 for this test."""
    c = Q(693, 1000)
    d = Q(1, 6)
    row_set = list(product((0, 1), repeat=4))
    height = {}
    for row in row_set:
        loss = min(c*sum(row[i:]) + d*(i-sum(row[:i])) for i in range(5))
        height[row] = loss/(2*c)
    cases = 0
    for rows in product(row_set, repeat=3):
        present = [row for row in rows if any(row)]
        if not present:
            continue
        v = [height[row] for row in present]
        count = len(present)
        b = Q(sum(value > 0 for value in v), count)
        entropy_lower = Q(0)
        for column in zip(*present):
            q = Q(sum(column), count)
            if q:
                z = (1-q)/(1+q)
                entropy_lower += 2*q*(z+z**3/3+z**5/5)
        loss = Q(0)
        previous = Q(0)
        for level in sorted(set(v) - {Q(0)}):
            length = Q(sum(value >= level for value in v), count)
            loss += (level-previous)*Q(4, 5)*(b-length)*(1-(1-length/b)**5)
            previous = level
        assert loss <= 4*sum(v)/count
        assert loss <= Q(21, 16)*entropy_lower
        cases += 1
    print("Second layer finite cases:", cases)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    constants()
    positive_derivative_check()
    layer_check()
