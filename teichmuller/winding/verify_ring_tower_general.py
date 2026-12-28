"""Adjacent ordered stages: exact finite certificate for every level.
Only Python's standard library. See ring-tower-general.md.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod

from verify_ring_order_two import (conditions, evaluate, expand, lifted, local_transfer,
                                   modcomm, mr, reduced, require, zeros)

PRIME = 61
POLES = (1, 2, 3)
T = tuple(Q(1, prod(x-y for y in POLES if y != x)) for x in POLES)
A = tuple(w*x*(x+1)**2 for w, x in zip(T, POLES))
B = tuple(w*(x+2)**3 for w, x in zip(T, POLES))
I = (0, 0, 0)
VAR = ((1, 0, -1), (0, 1, -1))
VEC = tuple(mr(v, PRIME) for v in T[:2])


def motion(weight, colors):
    # Action on v and t tensor u; last residue is determined by the zero sum.
    def sample(t=I, u=I, v=I):
        residues = [((a, x, z), (0, b, y), (0, 0, c))
                    for a, b, c, x, y, z in zip(*colors, t, u, v)]
        _, flow = local_transfer(weight, POLES, residues)
        return ([m[0][2] for m in flow[:2]] +
                [t[i]*flow[j][1][2] + flow[i][0][1]*u[j]
                 for i, j in product(range(2), repeat=2)])
    columns = [sample(v=x) for x in VAR]
    columns.extend(sample(t=x, u=y) for x, y in product(VAR, repeat=2))
    return reduced(tuple(zip(*columns)), PRIME)


def seeds(colors):
    return tuple(motion(w, colors) for w in (3, 5))


def cutter(two):
    e, f = two
    return evaluate(e, f, PRIME, expand(conditions()), [(0, 0, 1)])[0, 0, 1]


def flatten(pair):
    return sum(pair[0]+pair[1], ())


def append(pair, generators, j=0):
    return tuple(modcomm(a, gen[j], PRIME) for a, gen in zip(pair, generators))


def local_matrix(pair):
    h, g = pair
    require(not any(any(row) for row in h[2:]) and not any(any(row[:2]) for row in h),
            "first motion must be binary")
    require(not any(any(row) for row in g[1:3]+g[5:]) and not any(any(row[:5]) for row in g),
            "terminal motion and readout must be binary")

    def contract(row):
        return tuple(sum(a*b for a, b in zip(VEC, row[2*i:])) % PRIME for i in range(2))

    a = tuple(contract(row[2:]) for row in h[:2])
    b = tuple(contract(row[5:]) for row in g[3:5])
    c = contract(g[0][5:])
    return ((0, 0, 0)+c,)+tuple((0, 0, 0)+row for row in b)+tuple((0,)+row+(0, 0) for row in a)


def select(rows):
    pivots = {}
    for i, row in enumerate(rows):
        v = list(row)
        while any(v):
            j = next(k for k, x in enumerate(v) if x)
            if j not in pivots:
                pivots[j] = [x*pow(v[j], -1, PRIME) % PRIME for x in v]
                yield i
                break
            v = [(x-v[j]*a) % PRIME for x, a in zip(v, pivots[j])]


def rank(rows):
    return len(list(select(rows)))


def basis(data):
    return [data[i] for i in select(map(flatten, data))]


def size(rows):
    projected = [sum(local_matrix(pair), ()) for pair in rows]
    return len(rows), rank(projected), rank([r[5:] for r in projected])


def check():
    require(T == (Q(1, 2), -1, Q(1, 2)) and VEC == (31, 60), "edge")
    # Both suffix colors give zero, also checked directly here.
    for colors in ((I, B, I), (B, I, B)):
        require(cutter(seeds(colors)) == zeros(6), "equal outer colors")

    generators = (seeds((A, I, B)), tuple(reduced(lifted(w, POLES, A, B), PRIME) for w in (3, 5)))
    seed = tuple(map(cutter, generators))
    # Independent extraction of the terminal bilinear motion without its output row.
    check_data = cutter(seeds((A, B, I)))
    require(tuple(v[2:] for v in check_data[:2]) == tuple(v[5:] for v in seed[1][3:5]),
            "terminal six vs nine")
    matrix = local_matrix(seed)
    require(matrix == ((0, 0, 0, 20, 34), (0, 0, 0, 8, 15), (0, 0, 0, 40, 28),
                       (0, 0, 38, 0, 0), (0, 29, 1, 0, 0)), "alternating matrix")
    require(rank(matrix[1:]) == 4, "invertible on the two colors")
    example = modcomm(local_matrix(append(seed, generators)), matrix, PRIME)
    require(sum(x*y for x, y in zip(example[0][1:3], VEC)) % PRIME == 21, "weight 425")
    print("PASS: alternating collapse, both suffixes, independent transfer, weight 425.")

    # Only the generator weights 3 and 5 are needed. All spaces at a fixed
    # offset are homogeneous. Before taking commutators retain the full pair.
    spaces = {0: [seed]}
    for i in range(1, 25):
        spaces[i] = basis([append(v, generators, j) for j, w in enumerate((3, 5))
                           for v in spaces.get(i-w, [])])
    for i, expected in zip(range(19, 25), (10, 7, 11, 12, 12, 12)):
        space = spaces[i]
        require(size(space) == (expected, 6, 4), ("offset", i, size(space)))
        print("offset", i, "full pair / projected / lower ranks", size(space))
        if i <= 21:
            continue
        images = [space]
        for j in range(3):
            images.append(basis([append(v, generators) for v in images[-1]]))
            require(size(images[-1]) == (11, 6, 4), ("shift", i, j+1))
        require(len(basis(images[1]+images[3])) == 11, ("period", i))
    print("PASS: shift by three has period two on the subspaces after its first step.")
    print("PASS: two free top coordinates at every offset >= 19 modulo", PRIME)


if __name__ == "__main__":
    check()
