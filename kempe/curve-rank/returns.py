"""Closed-path monodromy for simple real binary forms with real roots."""
import argparse
from itertools import combinations
from math import comb, gcd

if __package__:
    from .select_rank import multiply, project, rank, sym
else:
    from select_rank import multiply, project, rank, sym


def minimum_states(r, s):
    if r < 1 or s < 0:
        raise ValueError("Require 2r >= 2 real roots and s >= 0 conjugate pairs.")
    return min((r // gcd(r, i) * comb(s, j), i, j) for j in range(s+1)
               if 0 <= (i := r+s-2*j) <= 2*r)


def enumerate_orbits(r, s):
    """Independent finite check. Bits 0,...,2r-1 weigh one, remaining bits weigh two."""
    slots = 2*r+s
    mask = (1 << slots)-1
    real = (1 << (2*r))-1

    def unoriented(b):
        return min(b, b ^ mask)

    def generators(b):
        x = b & real
        yield unoriented((b & ~real) | (x >> (2*r-2)) | ((x << 2) & real))
        for j in range(2*r, slots-1):
            if ((b >> j) & 3) in (1, 2):
                yield unoriented(b ^ (3 << j))

    unvisited = set()
    for j in range(s+1):
        i = r+s-2*j
        if not 0 <= i <= 2*r:
            continue
        for reals in combinations(range(2*r), i):
            node = sum(1 << k for k in reals)
            for pairs in combinations(range(2*r, slots), j):
                unvisited.add(unoriented(node + sum(1 << k for k in pairs)))
    sizes = []
    while unvisited:
        todo = [unvisited.pop()]
        size = 0
        while todo:
            x = todo.pop()
            size += 1
            for y in generators(x):
                if y in unvisited:
                    todo.append(y)
                    unvisited.remove(y)
        sizes.append(size)
    return sorted(sizes)


def check_sextic():
    matrices = []
    for j in (1, -1, 1):
        a = multiply([-1, 1], [5, -2*j, 1])
        b = multiply([1, 1], [5, 2*j, 1])
        h = sym(a, b)
        assert rank(h) == 2
        assert project(h) == multiply(a, b) == [-25, 0, 19, 0, 5, 0, 1]
        matrices.append(h)
    assert matrices[0] == matrices[2] and matrices[0] != matrices[1]
    assert [m[1][1] for m in matrices] == [49, 9, 49]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("counts", nargs="*", type=int, metavar="COUNT",
                        help="r s: half the real-root count, then conjugate-pair count")
    counts = parser.parse_args().counts
    if counts:
        if len(counts) != 2 or counts[0] < 1 or counts[1] < 0:
            parser.error("pass two counts: r >= 1 and s >= 0")
        m, i, j = minimum_states(*counts)
        print(f"Minimum {m} states; one factor takes {i} real roots and {j} pairs.")
        return
    check_sextic()
    cases = 0
    for d in range(1, 10):
        for r in range(1, d+1):
            s = d-r
            sizes = enumerate_orbits(r, s)
            m, _, _ = minimum_states(r, s)
            assert sizes[0] == m
            assert (m == 1) == (s in (0, r))
            cases += 1
    print(f"PASS: all orbits for {cases} root patterns through degree 18.")
    print("Sextic: same seven coefficients; H[1,1] = 49 -> 9 -> 49.")


if __name__ == "__main__":
    main()
