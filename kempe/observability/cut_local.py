"""Exact, unnormalised tests for cut-local.md. No numerical eigenvalues."""
from fractions import Fraction as F
from math import gcd

if __package__:
    from .tree import inertia
else:
    from tree import inertia


def compare_cycle(weights, level=1):
    """Signs of L - level*I on all n vertices, including the constant."""
    n = len(weights)
    assert n >= 3 and min(weights) >= 0
    rows = [[F(0)]*n for _ in range(n)]
    for i, weight in enumerate(weights):
        j = (i+1) % n
        rows[i][i] += weight - level
        rows[j][j] += weight
        rows[i][j] -= weight
        rows[j][i] -= weight
    return inertia(rows)  # negative, zero, positive


def nine():
    cases = [
        (F(0), (3, 3, 3)),
        (F(1, 100), (3, 0, 6)),
        (F(1, 4), (3, 0, 6)),
        (F(1, 2), (3, 2, 4)),
        (F(3, 5), (5, 0, 4)),
        (F(2, 3), (5, 1, 3)),
        (F(3, 4), (6, 0, 3)),
    ]
    for s, expected in cases:
        weights = [1-s, 1-s, 2*s]*3
        assert sum(weights) == 6
        assert compare_cycle(weights) == expected
        print(f"n=9, s={s}: {expected}")
    # Direct bracket on the quadratic gain at a small, nonzero s.
    s = F(1, 1000)
    weights = [1-s, 1-s, 2*s]*3
    assert compare_cycle(weights, 1+F(149, 100)*s*s) == (3, 0, 6)
    assert compare_cycle(weights, 1+F(151, 100)*s*s) == (5, 0, 4)
    print("n=9, s=1/1000: 1.49 < (lambda_4-1)/s^2 < 1.51")


def twenty():
    base = [F(3, 2), F(2), F(3, 2), F(0)]*5
    uniform = [F(5, 4)]*20
    # Move 1/20 across every cut, taking it off each middle edge.
    perturb = [F(3, 2), F(39, 20), F(3, 2), F(1, 20)]*5
    assert sum(base) == sum(perturb) == sum(uniform) == 25
    assert compare_cycle(base) == (5, 5, 10)
    # a=(9 sqrt(5)-19)/8 > 7/50. Here beta^2<=1/20<a/2.
    assert (F(7, 50)*8+19)**2 < 81*5
    threshold = 1-F(7, 50)*F(1, 4)/(4*25)
    assert compare_cycle(perturb, threshold)[0] > 5
    assert compare_cycle(uniform, F(103, 100)) == (5, 0, 15)
    print(f"n=20: perturbed lambda_6 < {threshold}; uniform lambda_6 > 103/100")


def denominator_checks():
    count = 0
    for d in range(1, 51):
        x = 2-F(4, d*d)
        y = 2-F(3, d*(d+1))
        assert x.denominator == d*d//gcd(d*d, 4)
        assert y.denominator == d*(d+1)//gcd(d*(d+1), 3)
        for twice_cos in (x, y):
            last, current = 2, twice_cos
            for m in range(1, 33):
                assert current.denominator == twice_cos.denominator**m
                count += 1
                last, current = current, twice_cos*current-last
    assert 2-F(4, 16) == 2-F(3, 12) == F(7, 4)
    print("Multiple-angle denominator checks:", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    nine()
    twenty()
    denominator_checks()
