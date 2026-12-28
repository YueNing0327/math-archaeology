"""Three incident lines: exact checks for pencil.md.

Run from the repository root: python -B kempe/curve-rank/pencil.py
Only standard-library rational arithmetic plus the helpers in plane.py.
"""
from fractions import Fraction as Q
from itertools import combinations

if __package__:
    from .plane import (all_partitions, combine, difference, doubled, flats, product,
                        reduce_vector, relation)
else:
    from plane import (all_partitions, combine, difference, doubled, flats, product,
                       reduce_vector, relation)


def scale(c, x):
    return tuple(c * a for a in x)


def rank(rows):
    basis = []
    for row in rows:
        reduced = reduce_vector(row, basis)
        if any(reduced):
            pivot = next(i for i, c in enumerate(reduced) if c)
            basis.append((pivot, reduced))
    return len(basis)


def ray_ratio(origin, a, b):
    u, v = difference(a, origin), difference(b, origin)
    j = next(i for i, value in enumerate(u) if value)
    ratio = Q(v[j], u[j])
    assert ratio > 0 and ratio != 1 and scale(ratio, u) == v
    return min(ratio, 1 / ratio)


def census():
    roots = ((1, -2), (1, 2), (2, -1), (2, 1), (1, -3), (1, 3), (3, -1), (3, 1))
    stations = all_partitions(roots)
    h = doubled(product(*roots[:4]), product(*roots[4:]))
    i = stations.index(h)
    triples = [line for line in flats(stations, 1) if len(line) == 3]
    assert {sum(j in line for line in triples) for j in range(35)} == {0, 1, 3}
    ratios = sorted(ray_ratio(h, *(stations[j] for j in line if j != i))
                    for line in triples if i in line)
    assert ratios == [Q(1, 49), Q(1, 49), Q(49, 625)]
    print("35 partitions: incident line counts 0/1/3; at H:", *ratios)


def check_quartic(f):
    # Opposite signs at consecutive samples -infinity, -1, 0, 1, infinity.
    values = (f[0], sum((-1)**i * a for i, a in enumerate(f)), f[-1], sum(f), f[0])
    assert all(x * y < 0 for x, y in zip(values, values[1:]))


def check(s, t, epsilon=1, sigma=1):
    # Desired near/far ratios are s^2 and t^2.  R_i = sqrt(k_i) * P_i.
    roots = ((1 - s) / (1 + s), Q(1), (1 + t) / (1 - t))
    mu = tuple(r**2 for r in roots)
    gap = mu[2] - mu[0]
    k = (gap / (mu[2] - mu[1]), Q(1), gap / (mu[1] - mu[0]))
    P = ((1, 0, -1), (1, 0, 1), (0, 2, 0))
    D = [scale(c, product(p, p)) for c, p in zip(k, P)]
    F = scale(epsilon / gap, combine(mu[2], D[0], -mu[0], D[2]))
    G = scale(epsilon * sigma / gap, difference(D[0], D[2]))
    check_quartic(F)
    check_quartic(G)
    # Any common root must annihilate both X^2-Y^2 and 2XY.
    for value, square in zip(mu, D):
        assert combine(1, F, -sigma * value, G) == scale(epsilon, square)

    origin = doubled(F, G)
    stations, ratios = [origin], []
    for i, j in combinations(range(3), 2):
        p, q = roots[j], roots[i]
        axis = scale(k[i] * k[j], relation(P[i], P[j]))
        # Crossed factors X +/- sqrt(k_i*k_j) * Y.  Build their
        # symmetrized product without choosing irrational square roots.
        pair = []
        for sign in (1, -1):
            X = combine(p, D[i], sign * q, D[j])
            Y = scale(p + sign * q, product(P[i], P[j]))
            matrix = combine(1, doubled(X, X), -k[i] * k[j], doubled(Y, Y))
            h = scale(sigma / (mu[j] - mu[i])**2, matrix)
            assert difference(h, origin) == scale(-sigma / (p - sign * q)**2, axis)
            pair.append(h)
        stations.extend(pair)
        ratios.append(ray_ratio(origin, *pair))
    assert ratios == [s**2, ((s + t) / (1 + s*t))**2, t**2]
    assert len(set(stations)) == 7
    assert rank(difference(h, origin) for h in stations) == 3
    for h in stations:
        assert rank(h[i:i+5] for i in range(0, 25, 5)) == 2
        readout = [0] * 9
        for index, value in enumerate(h):
            readout[sum(divmod(index, 5))] += value
        assert tuple(readout) == scale(2, product(F, G))
    print(f"sqrt ratios {s}, {t}, signs {epsilon:+}/{sigma:+}: 7 points, third ratio {ratios[1]}")


if __name__ == "__main__":
    census()
    check(Q(1, 7), Q(1, 7))
    check(Q(1, 2), Q(2, 3), -1, 1)
    check(Q(4, 5), Q(1, 6), 1, -1)
    check(Q(1, 1000), Q(999, 1000), -1, -1)
