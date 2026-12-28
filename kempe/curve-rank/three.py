"""Verify 8 -> 10, and the 12-point extension. Standard library, exact integers.

Run from the repository root: python -B kempe/curve-rank/three.py
"""
from itertools import combinations
from math import isqrt

if __package__:
    from .arms import echelon
    from .census4 import full_closure
    from .plane import all_partitions, combine, difference, pairings, product
else:
    from arms import echelon
    from census4 import full_closure
    from plane import all_partitions, combine, difference, pairings, product


def check_core(stations, core):
    """All matrices are doubled. Check every eight-set in the entire fibre."""
    n = isqrt(len(stations[0]))
    assert len(core) == 10 and len(set(core)) == 10
    assert len(echelon(h[i:i+n] for h in core for i in range(0, n*n, n))) == 4
    assert all(len(echelon((difference(y, x), difference(z, x)))) == 2
               for x, y, z in combinations(core, 3))
    indices = tuple(sorted(stations.index(h) for h in core))
    for selected in combinations(indices, 8):
        assert full_closure(stations, selected) == (3, indices)
    print(f"{len(stations)} points: support 4, no triple in core, "
          "45/45 eight-sets close to the same 10 points.")


def verify():
    six = all_partitions(tuple((1, -i) for i in range(1, 7)))
    check_core(six, six)

    positive = (1, 9, 10, 5, 6, 11)
    roots = tuple((1, sign * a) for a in positive for sign in (-1, 1))
    stations = all_partitions(roots)
    assert len(stations) == 462
    core = [h for h in stations if not any(h[row*7+col]
            for row in (1, 3, 5) for col in range(7))]
    check_core(stations, core)

    p = (1, 0, -91, 0)
    factors = [combine(1, p, c, (0, 0, 0, 1)) for c in (-90, 90, -330, 330)]
    assert product(*factors) == product(*roots)
    line = pairings(*factors)
    assert set(line).intersection(core) == {line[0]}
    assert line[1][24] and line[2][24]  # t^3 by t^3
    expected = tuple(sorted(stations.index(h) for h in core + list(line[1:])))
    for extra in line[1:]:
        seeds = tuple(stations.index(h) for h in core + [extra])
        assert full_closure(stations, seeds) == (4, expected)
    print("Either exterior point gives the same 12-point four-flat.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    verify()
