"""Exact seven- and six-point three-flats in arms.md. No nonstandard dependencies.

Run from the repository root: python -B kempe/curve-rank/arms.py
All polynomials are homogeneous: the tuples list coefficients from X^d to Y^d.
Matrices are doubled and flattened, as in plane.py.
"""
from fractions import Fraction as Q
from math import gcd

if __package__:
    from .plane import (all_partitions, combine, difference, doubled, flats,
                        pairings, product, reduce_vector)
else:
    from plane import (all_partitions, combine, difference, doubled, flats,
                       pairings, product, reduce_vector)


def echelon(vectors):
    basis = []
    for vector in vectors:
        row = reduce_vector(vector, basis)
        divisor = gcd(*row)
        if divisor:
            pivot = next(i for i, x in enumerate(row) if x)
            basis.append((pivot, tuple(x // divisor for x in row)))
    return basis


def verify_space(labels, all_points, triples, plane_size):
    names, points = list(labels), list(labels.values())
    assert len(set(points)) == len(points)
    origin = points[0]
    directions = echelon(difference(point, origin) for point in points[1:])
    assert len(directions) == 3
    # Filter the ENTIRE rank-two fibre, not just the named points.
    actual = {h for h in all_points if not any(reduce_vector(difference(h, origin), directions))}
    assert actual == set(points)
    lines = flats(points, 1)
    assert max(map(len, lines)) == 3
    named = {frozenset(names[i] for i in line) for line in lines if len(line) == 3}
    assert named == {frozenset(triple) for triple in triples}
    planes = flats(points, 2)
    assert max(map(len, planes)) == plane_size
    return sum(len(plane) == plane_size for plane in planes)


def ratio(origin, near, far):
    u, v = difference(near, origin), difference(far, origin)
    j = next(i for i, c in enumerate(v) if c)
    r = Q(u[j], v[j])
    assert 0 < r < 1 and all(x == r * y for x, y in zip(u, v))
    return r


def octic_examples():
    roots = ((1, -2), (1, 2), (2, -1), (2, 1), (1, -3), (1, 3), (3, -1), (3, 1))
    all_points = all_partitions(roots)
    assert len(all_points) == 35

    def station(indices):
        assert len(set(indices)) == 4
        a, b = (product(*(f for j, f in enumerate(roots) if (str(j) in indices) == tag))
                for tag in (True, False))
        return doubled(a, b)

    groups = dict(A="0123", B="0145", C="0167", D="0246", E="0257",
                  F="0347", G="0356", U="0146", V="0245")
    h = {name: station(indices) for name, indices in groups.items()}
    star = {i: h[i] for i in "ABCDEFG"}
    chain = {i: h[i] for i in "ABCFGUV"}
    assert verify_space(star, all_points, ("ABC", "ADE", "AFG"), 5) == 3
    assert verify_space(chain, all_points, ("ABC", "AFG", "FUV"), 5) == 2
    print("Octic: 35 partitions, star and chain have 7 points each.")
    print("Middle line of chain, AG/AF =", ratio(h["A"], h["G"], h["F"]))


def sextet():
    roots = tuple((1, s * k) for k in (1, 9, 10, 5, 6, 11) for s in (-1, 1))
    all_points = all_partitions(roots)
    assert len(all_points) == 462
    P, unit = (1, 0, -91, 0), (0, 0, 0, 1)
    blocks = [combine(1, P, c, unit) for c in (-90, 90, -330, 330)]
    assert product(*blocks) == product(*roots)
    origin, left, right = pairings(*blocks)
    quadratics = {r: (1, 0, -r) for r in (1, 81, 100, 25, 36, 121)}

    def grouped(r):
        first = {1, 81, r}
        return doubled(*(product(*(q for k, q in quadratics.items() if (k in first) == tag))
                         for tag in (True, False)))

    assert grouped(100) == origin
    points = dict(A=origin, B=left, C=right, D=grouped(25), E=grouped(36), F=grouped(121))
    total = verify_space(points, all_points, ("ABC",), 4)
    print(f"Degree 12: 462 partitions, 6 in the flat, 1 triple, {total} four-point planes.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    octic_examples()
    sextet()
