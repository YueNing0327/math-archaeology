"""Finite checks for the endpoint filtration. Only Python's standard library."""
from verify_ring_bridge_poles import comm, expand, mul, polynomial, response, sub, zeros
from verify_ring_edge_depth_finite import insert, require, small_bracket
from verify_ring_order_two import (addscaled, conditions, evaluate, expand as poly_terms,
                                   ident, numeric, reduced)


def indices(parts):
    return tuple(len(block)+1 for block in parts)


def word(atoms, letters):
    value = ident(len(atoms[0]))
    for i in letters:
        value = mul(value, atoms[i])
    return value


def blocks(table, atoms):
    weight = len(table).bit_length()-1
    left = [zeros(len(atoms[0])) for _ in range(weight)]
    right = left.copy()
    for i, coeff in enumerate(table):
        if not coeff:
            continue
        parts = format(i, f"0{weight}b").split("1")
        front, end = len(parts[0]), len(parts[-1])
        left[front] = addscaled(left[front], word(atoms, indices(parts[1:])), coeff)
        right[end] = addscaled(right[end], word(atoms, indices(parts[:-1])), coeff)
    return left, right


def scalar_and_shear(table):
    for s1 in (2, 3):
        r = [1, 2, -1, 5, 0, 3, 4, 2, -1]
        t = [0, 7, 3, 1, -5, 6, 2, 4, 11]
        s = [1, s1, 3, 0, -2, 1, -4, 0, 3]
        raw = [((x, y), (0, z)) for x, y, z in zip(r, t, s)]
        normalized = [((x, y), (0, int(i == 0))) for i, (x, y) in
                      enumerate(zip(expand(r, s, 8), expand(t, s, 8)))]
        data = blocks(table, raw)
        require(data == blocks(table, normalized), ("scalar cancellation", s1))
        require(data[0][0][0][1] != 0, "nonvacuous example")
        for slope in (-7, 1):
            sheared = [((x, y+slope*(z-x)), (0, z)) for x, y, z in zip(r, t, s)]
            require(blocks(table, sheared) == data, ("shear", slope, s1))
    print("PASS: scalar factor and shear, including equal diagonal first coefficients.")


def residual(table):
    # No convergence restriction: check the marked-word identity before evaluation.
    def atom(k):
        return tuple(tuple((3*i + k*j + k*k + i*j) % 7 - 3 if i <= j else 0
                           for j in range(4)) for i in range(4))
    atoms = [ident(4)] + [atom(i) for i in range(1, 13)]
    left, right = blocks(table, atoms)

    def change(i):
        out = zeros(4)
        for k, (p, q) in enumerate(zip(left, right)):
            u = atoms[i+k]
            out = addscaled(out, sub(mul(u, p), mul(q, u)), 1)
        return out
    require(change(1) == zeros(4), "stationary first letter")
    require(change(2) != zeros(4), "nonvacuous variation")
    for n in range(5):
        for x in range(1 << n):
            unit = [int(i == x) for i in range(1 << n)]
            inserted = insert(unit, table, n, 8)
            actual = zeros(4)
            for i in range(1 << (n+7), 1 << (n+8)):
                if inserted[i]:
                    product = word(atoms, indices(format(i, "b").split("1")[1:]))
                    actual = addscaled(actual, product, inserted[i])
            expected = zeros(4)
            if not n or x >= 1 << (n-1):
                letters = indices(format(x, "b").split("1")[1:]) if n else ()
                expected = mul(left[0], word(atoms, letters))
                for j, v in enumerate(letters):
                    delta = mul(mul(word(atoms, letters[:j]), change(v)),
                                word(atoms, letters[j+1:]))
                    expected = addscaled(expected, delta, 1)
            require(actual == expected, ("residual", n, x))
    print("PASS: marked-word identity on all 31 residual words of lengths 0 to 4.")


def tower():
    p = 61
    terms = poly_terms(conditions())
    moved = {(i+1, j, k): v for (i, j, k), v in terms.items()}
    pos = (0, 0, 1)
    for m in (3, 6):
        bottom = polynomial([-2]*m)
        top = polynomial(range(m))
        e, f = [reduced(response(top, bottom, w), p) for w in (3, 5)]
        for rule in (terms, moved):
            require(evaluate(e, f, p, rule, [pos])[pos] == zeros(m), ("one end", m))
    for first, second in (((0, 0, 0), (0, 1, 1)), ((0, 1, 1), (0, 0, 0))):
        mats, _ = numeric((1, 2, 3), first, second)
        e, f = [reduced(mat, p) for mat in mats[:2]]
        x, y = [evaluate(e, f, p, rule, [pos])[pos] for rule in (terms, moved)]
        z = reduced(comm(x, e), p)
        for a in (x, y, z):
            require(a != zeros(9), "nonzero on two ends")
            for i, row in enumerate(a):
                for j, entry in enumerate(row):
                    require(not entry or (i in (0, 3, 4) and j >= 5), ("support", i, j))
            for b in (x, y, z):
                require(mul(a, b) == zeros(9), "two actions")
    print("PASS: two repeated-pole examples and both double-end orders modulo 61.")


if __name__ == "__main__":
    raw = small_bracket(3, 5)
    scalar_and_shear(raw)
    residual(raw)
    tower()
