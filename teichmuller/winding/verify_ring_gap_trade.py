"""Trade tests for the weight-32 pair. Integer coefficients, no third-party packages."""
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, gcd, prod
from verify_ring_gap_compare import control, left, right
from verify_ring_gap_star import depth


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


# Position -1 is zero and -2 is one. Each of four formal exponents uses 5 bits.
def unpack(code):
    return tuple((code >> (5*i)) & 31 for i in range(4))


@cache
def symbol(tree, points):
    out = Counter()
    if isinstance(tree, str):
        w = {"E": 2, "F": 4, "G": 6}[tree]
        for i in range(w+1):
            if (points[0] == -1 and i) or (points[1] == -1 and i < w):
                continue
            key = sum(a << (5*j) for a, j in zip((i, w-i), points) if j >= 0)
            out[key] += (-1)**i*comb(w, i)
    else:
        for (f, g), sign in ((tree, 1), (tree[::-1], -1)):
            r = depth(f)
            for i in range(depth(g)+1):
                p = symbol(f, points[i:i+r+1])
                if not p:
                    continue
                q = Counter(symbol(g, points[:i+1]+points[i+r+1:]))
                if i:
                    q.subtract(symbol(g, points[:i]+points[i+r:]))
                for j, b in q.items():
                    if b:
                        for k, a in p.items():
                            out[k+j] += sign*a*b
    return {k: a for k, a in out.items() if a}


def read(indices, absent=-1):
    points = tuple(indices.index(j) if j in indices else absent for j in range(9))
    p = Counter(symbol(left, points))
    p.subtract(symbol(right, points))
    q = symbol(control, points)
    return [{unpack(k): a for k, a in f.items() if a} for f in (p, q)]


def shift(p, step):
    for i in range(4):
        out = Counter()
        for k, c in p.items():
            for j in range(k[i]+1):
                out[k[:i]+(j,)+k[i+1:]] += c*step**(k[i]-j)*comb(k[i], j)
        p = {k: a for k, a in out.items() if a}
    return p


def marginal(poly, keep):
    out = Counter()
    for k, c in poly.items():
        out[tuple(k[i] for i in keep)] += c
    return {k: c for k, c in out.items() if c}


def measured():
    # Evaluate omitted variables at one directly, not by shifting.
    sample = (0, 1, 2, 3)
    zero = read(sample)
    actual = read(sample, -2)
    for index, (leading, projected) in enumerate(zip(zero, actual)):
        require(shift(leading, -1) == projected, "translation")
        require(sum(c*prod(y**j for y, j in zip((1, 3, 4, 5), a))
                    for a, c in leading.items()) == (266499072000, -752467968000)[index],
                "previous test")
        require(len(projected) == (10498, 10874)[index], "sizes")
        for indices in combinations(range(4), 3):
            require(not marginal(projected, indices), ("marginal", indices))
        require(all(sum(a) == 24 and min(a) > 0 for a in leading), "degree")
        require(shift(projected, 1) == leading, "all shifted moments")
        total = sum(c for c in projected.values() if c > 0)
        unit = gcd(*projected.values())
        levels = len({abs(c) for c in projected.values()})
        require(levels > 1, "not simple")
        print("PQ"[index], "four-coordinate projection: entries, positive, common divisor,",
              "primitive volume, different absolute weights:",
              len(projected), sum(c > 0 for c in projected.values()), unit, total//unit, levels)
    symbol.cache_clear()


def check_cores():
    counters = [Counter(), Counter()]
    groups = [{}, {}]
    for ix in combinations(range(9), 4):
        for i, f in enumerate(read(ix)):
            require(f, ("empty four-set", i, ix))
            for exps, c in f.items():
                require(min(exps) > 0 and sum(exps) == 24, ("first layer", ix, exps))
                fixed = tuple((j, a) for j, a in zip(ix, exps) if a > 1)
                block = tuple(j for j, a in zip(ix, exps) if a == 1)
                counters[i][len(block)] += 1
                if block:
                    groups[i].setdefault(fixed, {})[block] = c
    symbol.cache_clear()
    for i, families in enumerate(groups):
        counts = Counter()
        for fixed, table in families.items():
            s = 4-len(fixed)
            lower = Counter()
            for block, value in table.items():
                for small in combinations(block, s-1):
                    lower[small] += value
            require(not any(lower.values()), ("trade", fixed))
            require(len(table) >= 2**s, ("support", fixed))
            if s == 2:
                counts[len(table)] += 1
        print("PQ"[i], "coefficients by number of singletons:", dict(counters[i]),
              "pair tables:", sum(counts.values()), "minimum size:", min(counts),
              "four-entry tables:", counts[4])
        require(sum(counters[i].values()) == (172512, 174384)[i], "coefficient count")
        require(sum(counts.values()) == 684 and counts[4] == (0, 36)[i], "tables")
        require(min(counts) == (10, 4)[i], "fewest edges")
    key = ((0, 20), (1, 2))
    require(groups[1][key] == {(3, 5): -16, (3, 6): 16, (4, 5): 16, (4, 6): -16}, "square")
    require(len(groups[0][key]) == 10, "other slice")
    rows = [groups[i][key] for i in (0, 1)]
    require([(row[3, 5], row[3, 6]) for row in rows] == [(16, -32), (-16, 16)], "minor")
    print("PASS: the two coefficient queries have determinant -256.")


def check_bound():
    for d in range(1, 26):
        for r in range(2, d+1):
            m = d-r+2
            for b in range(2, d+2):
                require(b*max(2, m+2-b) >= 2*m, "induction")


if __name__ == "__main__":
    check_bound()
    measured()
    check_cores()
