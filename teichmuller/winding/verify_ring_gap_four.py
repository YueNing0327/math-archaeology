"""Exact jet checks for the length descent in ring-gap-four.md."""
from fractions import Fraction
from itertools import combinations, product
from math import prod

from verify_ring_gap_star import depth, make_evaluator


def require(value, message):
    if not value:
        raise ArithmeticError(message)


def mul(f, g, order):
    return tuple(sum(f[i]*g[d-i] for i in range(d+1)) for d in range(order+1))


def rank(rows):
    pivots = {}
    for row in rows:
        row = {key: Fraction(a) for key, a in row.items() if a}
        while row:
            p = min(row)
            if p not in pivots:
                pivots[p] = {key: a/row[p] for key, a in row.items()}
                break
            c = row[p]
            for key, a in pivots[p].items():
                row[key] = row.get(key, 0)-c*a
                if not row[key]:
                    del row[key]
    return len(pivots)


def coefficient_check():
    p, q = (2, -2, 2, 0, 0), (1, 0, 1, 0, 0)
    shapes = {"A": (1,), "B": p, "C": q,
              "D": tuple(Fraction(a, 4) for a in mul(p, p, 4)),
              "E": mul(p, q, 4), "G": mul(q, q, 4)}
    costs = dict(zip("ABCDEG", (1, 2, 2, 3, 3, 3)))
    for t, expected in ((2, 10), (3, 6), (4, 1)):
        rows = []
        for group in product(shapes, repeat=t):
            if sum(costs[z] for z in group) != 4:
                continue
            rows.append({i: prod(shapes[z][j] for z, j in zip(group, i))
                         for i in product(*(range(len(shapes[z])) for z in group))
                         if sum(i) <= 4})
        require(rank(rows) == len(rows) == expected, ("jet rank", t))
        print("sites", t+1, "jet rank", expected)
    # Homogeneous identities, degree at most ten, at 13 points.
    for v in range(-6, 7):
        L, U, V = (1-v)**2, 1, v*v
        def edge(i, j):
            return L**i*(U**j-V**j)+V**i*(L**j-U**j)+U**i*(V**j-L**j)
        f = v*(1-V)*(2+2*V-5*v)
        e = 2*(1+V-v)
        require((edge(1, 2), edge(1, 3), edge(2, 3), edge(1, 4)) ==
                (f, e*f, e**2*f//4, 3*e**2*f//4), ("edges", v))


def unpack(tree):
    if isinstance(tree, str):
        yield (tree,), 1
    else:
        for left, c in unpack(tree[0]):
            for right, d in unpack(tree[1]):
                yield left+right, c*d
                yield right+left, -c*d


def expand(tree):
    if not isinstance(tree, str):
        return (expand(tree[0]), expand(tree[1]))
    base = {"A": ("X", "Y"), "B": ("X", "Z"), "C": ("Y", ("X", "Y")),
            "D": ("Y", "Z"), "E": ("Y", ("X", "Z")),
            "G": ("Y", ("Y", ("X", "Y")))}[tree[0]]
    for _ in range(int(tree[1:])):
        base = ("X", base)
    return base


def verify_jets(tree, add_x):
    plain = expand(tree)
    if add_x:
        plain = ("X", plain)
    t = len(next(unpack(tree))[0])
    order = t+4
    r = depth(plain)
    evaluate = make_evaluator({z: ((2*i, 1),) for i, z in enumerate("XYZH", 1)}, order)
    slopes = (2, -3, 5, -7)[:t]
    tags = (3, -1, 6, -5, 12)[:t+1]
    sites = tuple((0, u) for u in slopes)+((1, 0),)
    measured = [0]*(order+1)
    for rest in combinations(range(1, r+1), t):
        positions = (0,)+rest+(r+1,)
        coords = [(0, 0)]*(r+1)
        scalar = 1
        for a, p in enumerate(sites):
            coords[positions[a]] = p
            scalar *= tags[a]**(positions[a+1]-positions[a]-1)
        for j, c in enumerate(evaluate(plain, tuple(coords))):
            measured[j] += scalar*c
    evaluate.cache_clear()

    def series(*seq):
        return seq+(0,)*(order+1-len(seq))

    def times(*terms):
        value = series(1)
        for item in terms:
            value = mul(value, item, order)
        return value

    def total(rows):
        return tuple(map(sum, zip(*rows)))

    z = []
    slots = []
    for i, u in enumerate(slopes):
        diff = tags[i]-tags[i-1]
        z.append(series(-diff, 0, diff*u*u))
        half = series(1, -u, u*u)
        q = series(1, 0, u*u)
        p = times(series(2), half)
        base = times(series(0, u*diff), series(1, 0, -u*u), series(2, -5*u, 2*u*u))
        slots.append({"A": base, "B": times(base, p), "C": times(base, q, z[i]),
                      "D": times(base, half, half), "E": times(base, p, q, z[i]),
                      "G": times(base, q, q, z[i], z[i])})
    rows = []
    for word, sign in unpack(tree):
        term = series(sign)
        for i, name in enumerate(word):
            term = times(term, slots[i][name[0]], *([z[i]]*int(name[1:])))
        rows.append(term)
    predicted = times(total(rows), total(z) if add_x else series(1))
    require(tuple(measured) == predicted and any(predicted), (tree, add_x, measured, predicted))


if __name__ == "__main__":
    coefficient_check()
    cases = (("D0", "A1"), ("A0", "E1"), ("A1", "G0"), ("B0", "C2"), ("B0", "B1"),
             ("C0", "C1"), ("B0", ("A1", "A0")), (("C0", "A0"), "A1"),
             ("A0", ("A0", ("A0", "A1"))))
    for tree in cases:
        for add_x in (False, True):
            verify_jets(tree, add_x)
    print("PASS: non-cyclic action vs star through relative order four:", 2*len(cases))
