"""Exact checks of the prefix error and the two-cell design in early-stop.md.

Run from the repository root: python -B kempe/early_stop.py
"""
from fractions import Fraction as Q
from itertools import product
from math import sqrt

from unequal import P, W, directions


def difference(x, y):
    return (x-y)/(1-x*y)


def check_prefixes():
    """Compare whole functions, not sampled positions, over Q[w]."""
    pool = (Q(1, 3), Q(3, 5), Q(5, 7), Q(17, 19))
    checked = zero = 0
    for ratios in product(pool, repeat=4):
        Z = directions(ratios)
        for target in pool + (Q(1, 5),):
            fit, residual = P(0), Q(1)
            energy = Q(0)
            for j, r in enumerate(ratios):
                size = residual/(1-r*target)
                fit += size*(Z[j+1]-r*Z[j])
                residual *= difference(r, target)
                energy += size**2 * (1-r*r)
                assert W*Z[0] == fit*P(1, target) + residual*W*Z[j+1]
                # Full-circle energies. Horizontal half-circle energies are half.
                assert energy*(1-target**2) + residual**2 == 1
                checked += 1
                zero += residual == 0
    return checked, zero


def check_budget(T, budget):
    bound = difference(budget, T)
    endpoint = difference(T*T, bound*bound)
    constrained = bound*bound <= endpoint
    grid = {T*Q(k, 12) for k in range(-12, 13)}
    if bound <= T:
        grid.update((bound, -bound))
    checked = 0
    for p in grid:
        first = max(abs(difference(p, y)) for y in (-T, T))
        assert (first <= budget) == (abs(p) <= bound)
        if first > budget:
            continue
        for q in grid:
            lower = max(abs(difference(p, y)*difference(q, y))
                        for y in (-T, Q(0), T))
            if constrained:
                assert lower >= endpoint
            else:
                # lower >= s^2 iff lower >= (T^2-lower)/(1-T^2 lower).
                assert lower >= difference(T*T, lower)
            checked += 1
    if constrained:
        assert max(abs(difference(bound, y)*difference(-bound, y))
                   for y in grid) == endpoint
    return checked


def main():
    checked, zero = check_prefixes()
    print(f"Exact polynomial and energy identities: {checked} prefixes, "
          f"{zero} exact fits")
    designs = sum(check_budget(T, T+(1-T)*Q(i, 10))
                  for T in (Q(1, 4), Q(1, 2), Q(4, 5)) for i in range(11))
    print(f"Endpoint/midpoint bounds: {designs} feasible rational designs")
    center = Q(5, 7)
    T = difference(Q(17, 19), center)
    assert T == -difference(Q(1, 3), center) == Q(1, 2)
    p = difference(Q(3, 5), T)
    assert p == Q(1, 7) and difference(T*T, p*p) == Q(3, 13)
    s = sqrt(4-sqrt(15))
    print(f"One cell optimized: {float(T):.6f} -> {float(T*T):.6f}")
    print(f"60% budget: 0.600000 -> {float(Q(3, 13)):.6f}")
    print(f"Two cells optimized: {(T+s)/(1+T*s):.6f} -> {s*s:.6f}")


if __name__ == "__main__":
    main()
