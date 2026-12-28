"""Exact rational center-jet test: 32, 55, or 94 free generators. See ring-edge-center.md.

Pure Python. Store both the centered and the all-small jet; a zero exponent
is a letter, never an instruction to delete a position.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, gcd, prod

from verify_ring_edge_drift import NEW_CORES
from verify_ring_edge_mixed import FAMILIES, require
from verify_ring_gap_four_seed import ihara, rank
from verify_ring_gap_five_lift import generators, relation, translate
from verify_ring_gap_six_lift import interpolate, symbols
from verify_ring_slope_upper import lifts


FIFTH = (
    "ZH", "YP", "PXY", "HXZ", "YYH", "J", "YHXY", "ZZXY",
    "QE", "HF", "ZG", "YI", "YYZXY", "YPE", "ZHE", "YZF", "YYG", "YYYYXY",
    "YYHE", "YZZE", "YYYF", "YYYZE", "YYYYYE",
)
# Omit the single troublesome YQ, but retain both of its first descendants.
SIXTH = (
    "ZP", "QXY", "PXZ", "HYZ", "ZYH", "XYQ",
    "K", "L", "YPXY", "ZHXY", "ZZXZ", "YYYH",
    "RE", "PF", "HG", "ZI", "YJ", "YYHXY", "YZZXY",
    "YQE", "ZPE", "HHE", "YHF", "ZZF", "YZG", "YYI", "YYYZXY", "EYQ",
    "YYPE", "YZHE", "ZZZE", "YYZF", "YYYG", "YYYYYXY",
    "YYYHE", "YYZZE", "YYYYF", "YYYYZE", "YYYYYYE",
)
GROUPS = FAMILIES + (NEW_CORES, FIFTH, SIXTH)
ORDINARY = "XYZHPQR"
MARKERS = "EFGIJKL"
COST = dict(zip(ORDINARY+MARKERS, (0, 1, 2, 3, 4, 5, 6, 0, 2, 3, 4, 5, 6, 6)))
# Each row: number of earlier bracket pivots, then small degrees of the new pivots.
CHECK = {
    4: [(0, "0"), (0, "12334"), (5, "2344"), (17, "344455"),
        (48, "45555555"), (101, "55555"), (195, "56"), (322, "6")],
    5: [(0, "0"), (0, "1233445"), (7, "2344455"), (30, "345555556"),
        (88, "4556666666666"), (199, "5666666666"), (402, "66667"),
        (711, "67"), (1181, "7")],
    6: [(0, "0"), (0, "12334455"), (8, "234445555666"), (43, "34"+"5"*4+"6"*9),
        (143, "45"+"6"*6+"7"*12), (351, "566"+"7"*16), (759, "6"+"7"*9+"8"),
        (1432, "77888"), (2527, "78"), (4184, "8")],
}


def core_table(band):
    for j, group in enumerate(GROUPS[:band+1]):
        for name in group:
            require(name == "EYQ" or all(c in ORDINARY for c in name[:-1]), ("nest", name))
            require(sum(COST[c] for c in name) == j, ("cost", name))
            yield name, len(name) + 3*sum(c in MARKERS for c in name), j


def atoms(band):
    result = symbols()
    table = generators()
    for w in range(15, 10+2*band, 2):
        b, c, dimension = lifts(w)
        # The full depth-three ambiguity is reached by true triple brackets.
        triples = [(i, k, (w-9)//2-i-k) for i in range((w-9)//2+1)
                   for k in range((w-9)//2-i+1)]
        matrix = [[ihara(t, points) for t in triples]
                  for points in [(0, 1, a, b) for a in (2, 3, 4) for b in range(5, 11)]]
        require(rank(matrix, 1000003) == dimension, ("triple rank", w, dimension))
        table[w, 1] = translate({(w-1,): 1})
        table[w, 2] = translate({(i, w-2-i): a for i, a in enumerate(b)})
        table[w, 3] = translate({(i, k, w-3-i-k): a for (i, k), a in c.items()})
    result["I"] = relation(table, [(3, 17, 3), (5, 15, -10), (7, 13, 14), (9, 11, -13)], 5760)
    if band >= 5:
        result["J"] = relation(table, [(3, 19, 32), (5, 17, -105), (7, 15, 136),
                                        (9, 13, -85)], 172800)
    if band >= 6:
        result["K"] = relation(table, [(3, 21, 32), (7, 17, -539), (9, 15, 1815),
                                        (11, 13, -3038)], 87091200)
        result["L"] = relation(table, [(5, 19, 16), (7, 17, -103), (9, 15, 291),
                                        (11, 13, -470)], 87091200)
    for index, a in enumerate(ORDINARY):
        power = 2*index+2
        result[a] = {(power-j, j): (-1)**j*comb(power, j) for j in range(power+1)}
    return result


def jets(data, cutoff):
    # Key=(flag, total small degree, exponent word). Flag 0: first variable
    # is 1; flag 1: every variable is small, including the first.
    result = {}
    for name, poly in data.items():
        row = {(0, sum(k[1:]), k[1:]): c for k, c in poly.items() if sum(k[1:]) <= cutoff}
        row.update({(1, sum(k), k): c for k, c in poly.items() if sum(k) <= cutoff})
        result[name] = row
    return result


def bracket(left, right, cutoff):
    """Cyclic insertion, split according to which factor contains the center."""
    result = defaultdict(int)
    for f, g, sign in ((left, right, 1), (right, left, -1)):
        grouped = [[] for _ in range(cutoff+1)]
        for (off, degree, w), c in g.items():
            grouped[degree].append((off, w, c))
        for (a, m, u), x in f.items():
            for n in range(cutoff-m+1):
                for b, v, y in grouped[n]:
                    if b:
                        continue
                    z = sign*x*y
                    if not a:
                        result[0, m+n, u+v] += z
                        continue
                    # f misses the center. Insert its word at each small site of g.
                    for i, value in enumerate(v):
                        prefix, suffix = v[:i], v[i+1:]
                        first = (u[0]+value,) + u[1:]
                        last = u[:-1] + (u[-1]+value,)
                        result[0, m+n, prefix+first+suffix] += z
                        result[0, m+n, prefix+last+suffix] -= z
    # No center anywhere: use the cyclic formula, with the two possible shared ends.
    small_right = [(n, v, y) for (b, n, v), y in right.items() if b]
    if small_right:
        for (a, m, u), x in left.items():
            if a:
                for n, v, y in small_right:
                    if m+n > cutoff:
                        continue
                    first = (u[0]+v[-1],) + u[1:] + v[:-1]
                    last = u[:-1] + (u[-1]+v[0],) + v[1:]
                    for i in range(len(first)):
                        result[1, m+n, first[i:]+first[:i]] += x*y
                        result[1, m+n, last[i:]+last[:i]] -= x*y
    return {k: c for k, c in result.items() if c}


@cache
def intern(key):
    # Identical exponent words occur in many rows of the same depth.
    return key


def eliminate(rows, vector):
    """Only exact integer row additions, multiplications, and gcd divisions."""
    while vector:
        key = min(vector)
        if key not in rows:
            scale = gcd(*vector.values())
            rows[key] = {intern(j): w//scale for j, w in vector.items()}
            return key
        other = rows[key]
        x, y = vector[key], other[key]
        scale = gcd(x, y)
        vector = {j: w*(y//scale) for j, w in vector.items()}
        for j, w in other.items():
            vector[j] = vector.get(j, 0)-w*(x//scale)
        scale = gcd(*vector.values()) or 1
        vector = {j: w//scale for j, w in vector.items() if w}
    return None


def ray_checks(data, names, evaluate, cutoff):
    """Re-evaluate every input by non-cyclic insertion before any basis changes."""
    @cache
    def original(name, points):
        if len(name) == 1:
            if name in ORDINARY:
                return (points[0]-points[1])**(2+2*COST[name])
            return sum(c*prod(a**b for a, b in zip(points, w)) for w, c in data[name].items())

        def action(f, g):
            r = len(f)+3*sum(c in MARKERS for c in f)
            total = 0
            for i in range(len(points)-r):
                v = original(g, points[:i+1]+points[i+r+1:])
                if i:
                    v -= original(g, points[:i]+points[i+r:])
                total += original(f, points[i:i+r+1])*v
            return total

        return action(name[0], name[1:])-action(name[1:], name[0])

    for name, depth, cost in names:
        degree = 2*depth+2*cost
        small = tuple((i*i+2*i+3) % 23-11 for i in range(depth+1))
        coefficients = interpolate([original(name, (1,)+tuple(t*x for x in small[1:]))
                                    for t in range(degree+1)])
        test = Counter()
        for (off, q, word), c in evaluate(name).items():
            coords = small if off else small[1:]
            test[off, q] += c*prod(x**k for x, k in zip(coords, word))
        require(all(test[0, q] == c for q, c in enumerate(coefficients[:cutoff+1])),
                ("centered ray", name))
        if degree <= cutoff:
            require(test[1, degree] == original(name, small), ("all-small ray", name))
    if "R" in data and "K" in data:
        table = [[original(name, (1, y, 0)) for name in ("ZP", "YQ")] for y in (3, 4)]
        determinant = table[0][0]*table[1][1]-table[0][1]*table[1][0]
        require(determinant != 0, ("isolated cell", table))
        print("depth 2, offset 6, ZP and YQ minor:", determinant, flush=True)
    original.cache_clear()


def pbw_check(degrees, observed, cutoff):
    """Independent Hilbert-series check for the full degree profile of the jets."""
    trace, lie = Counter(), Counter()
    for d in range(1, 1+max(k[0] for k in degrees)):
        for q in range(cutoff+1):
            value = d*degrees[d, q] + sum(c*trace[d-i, q-j] for (i, j), c in degrees.items())
            trace[d, q] = value
            value -= sum(i*lie[i, q*i//d] for i in range(1, d) if d % i == q*i % d == 0)
            require(value == d*observed[d, q], ("PBW", d, q, value, observed[d, q]))
            lie[d, q] = value//d


def verify(band):
    cutoff = band+2
    data = atoms(band)
    seeds = jets(data, cutoff)

    @cache
    def evaluate(name):
        if len(name) == 1:
            return seeds[name]
        return bracket(seeds[name[0]], evaluate(name[1:]), cutoff)

    names = [("X", 1, 0), *core_table(band)]
    ray_checks(data, names, evaluate, cutoff)
    if band == 6:
        pilot = {}
        for name, d, _ in names:
            if d == 2:
                eliminate(pilot, evaluate(name))
        key = eliminate(pilot, evaluate("YQ"))
        require(key == (0, 6, (0, 6)) and min(q for off, q, _ in pilot[key] if off) == 6,
                "unshifted generator must exhibit the tie")
        print("unshifted YQ after elimination: q=m=6")
    codes_seen = set()
    all_rows, new_rows = {}, {}
    degrees, observed = Counter(), Counter()
    for d, (expected_old, expected_new) in enumerate(CHECK[band], 1):
        rows = {}
        # The earlier corrected letters still generate the same subalgebra.
        # Right-nested brackets span it. The previous echelon rows span BOTH jets.
        for r in range(1, d):
            for q, left in new_rows[r]:
                for n, right in all_rows[d-r]:
                    if q+n <= cutoff:
                        eliminate(rows, bracket(left, right, cutoff))
        old = set(rows)
        require(len(old) == expected_old, ("old", d, len(old)))
        codes = []
        for name, depth, _ in names:
            if depth == d:
                k = eliminate(rows, evaluate(name))
                require(k is not None and k[0] == 0, ("dependent or off center", name))
                codes.append(name+":"+"".join(map(str, k[2])))
                codes_seen.add(k[2])
        require(all(key[0] == 0 for key in rows), ("uncentered pivot", d))
        for (_, q, _), row in rows.items():
            require(all(not off or m > q for off, m, _ in row), ("early all-small", d, q))
            observed[d, q] += 1
        new = [(key[1], row) for key, row in rows.items() if key not in old]
        require(sorted(q for q, _ in new) == list(map(int, expected_new)), ("new", d))
        degrees.update((d, q) for q, _ in new)
        new_rows[d] = new
        all_rows[d] = [(key[1], row) for key, row in rows.items()]
        print(f"depth {d}: {len(old)} + {len(new)} = {len(rows)}", *codes, flush=True)
        intern.cache_clear()
    if band == 4:
        require(len(codes_seen) == 32 and not any(w[i:] in codes_seen for w in codes_seen
                                                 for i in range(1, len(w))), "suffix code")
    pbw_check(degrees, observed, cutoff)
    require(sum(degrees.values()) == len(names), "total")
    print(f"PASS: {len(names)} generators, exact center jets through order {cutoff}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--band", type=int, choices=(4, 5, 6), default=6)
    verify(parser.parse_args().band)
