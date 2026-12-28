"""Exact jet certificates for the sixteen infinite families in ring-edge-mixed.md."""
from math import comb

from verify_ring_gap_five import nest
from verify_ring_gap_five_lift import determinant
from verify_ring_gap_four import rank
from verify_ring_gap_six_lift import depth, evaluator, interpolate, symbols


FAMILIES = (
    ("E",),
    ("XY", "YE"),
    ("XZ", "YXY", "F", "ZE", "YYE"),
    ("YZ", "YXZ", "YYXY", "G", "HE", "YF", "YZE", "YYYE"),
)
CORE = [(name, depth(nest(name)), j)
        for j, group in enumerate(FAMILIES) for name in group]
EXPECTED = {
    2: (3, (), -16),
    3: (5, (), -128),
    4: (7, (11, 12), -8420264052403200),
    5: (7, (11, 12, 21, 13, 22, 23), -131677704233718908892452311449600),
    6: (7, (11, 12, 21, 13, 22, 31, 23, 32), 7835018082327457546595444295360897024000),
    7: (7, (11, 12, 21, 13, 22, 31, 23, 32, 24), 31581652053514926794068470047217215754240000),
}


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def read_jet(evaluate, length, core):
    name, original_depth, cost = core
    word = nest("X" * (length - original_depth) + name)
    bound = 2 * length + 2 * cost
    points = range(bound + 1)
    edge = [evaluate(word, (1, x) + (0,) * (length - 1)) for x in points]
    for gap in range(1, length):
        factor = (-1)**gap * comb(length - 1, gap)
        for x in points:
            placed = (1,) + (0,) * gap + (x,) + (0,) * (length - 1 - gap)
            require(evaluate(word, placed) == factor * edge[x], ("gap", name, length, gap, x))
    # Edge is x (1-x^2) (x^2-1)^(length-2) times a polynomial of degree <= 2j.
    one = interpolate(edge)
    reduced = one[:]
    require(reduced.pop(0) == 0, ("one active site", name, length))
    for _ in range(length - 1):
        quotient = [0] * (len(reduced) - 2)
        for n in range(len(quotient) - 1, -1, -1):
            quotient[n] = reduced[n+2]
            reduced[n] += quotient[n]
        require(not any(reduced[:2]), ("edge factor", name, length))
        reduced = quotient
    require(not any(reduced[2*cost+1:]), (length, core, reduced))
    row = {(1, i, 0): c for i, c in enumerate(one) if 1 <= i <= 7}
    # At (T0,T1,T2)=(0,0,1) only the final run of zeros remains.
    rays = [interpolate([evaluate(word, (1, x, b*x) + (0,) * (length - 2))
                         for x in points]) for b in range(7)]
    for total in range(2, 7):
        coefficients = interpolate([ray[total] for ray in rays])
        require(not any(coefficients[total+1:]), ("ray degree", name, length, total))
        for i in range(1, total):
            row[2, total, i] = coefficients[total-i]
    evaluate.cache_clear()
    return row


def certificate(evaluate, length):
    available = [core for core in CORE if core[1] <= length]
    rows = [read_jet(evaluate, length, core) for core in available]
    columns = sorted(set().union(*(set(row) for row in rows)))
    pivots = []
    for key in columns:
        if rank([{k: row.get(k, 0) for k in pivots+[key]} for row in rows]) > len(pivots):
            pivots.append(key)
    singles = [i for slots, i, _ in pivots if slots == 1]
    doubles = tuple(10*i + (s-i) for slots, s, i in pivots if slots == 2)
    require(singles == list(range(1, len(singles)+1)), ("singles", length))
    require(len(pivots) == len(rows), ("dependent", length))
    minor = determinant([[row.get(k, 0) for k in pivots] for row in rows])
    require((len(singles), doubles, minor) == EXPECTED[length], ("pivots", length, pivots, minor))
    low = [row for row, (_, _, cost) in zip(rows, available) if cost <= 1]
    low_minor = determinant([[row[k] for k in pivots[:len(low)]] for row in low])
    require(low_minor, ("low letters", length))
    for double in doubles:
        target = sum(divmod(double, 10))
        for a in range(1, length-2):
            for exponent in range(1, target-1):
                # Swapping the two slots covers the right-hand exponent too.
                if exponent > EXPECTED[a+1][0]:
                    require((length, double, a, exponent) == (7, 24, 1, 4), "missing slot")
    print(f"depth={length}: {len(rows)} rows, singles={len(singles)}, doubles={doubles}, "
          f"low minor={low_minor}, det={minor}")


if __name__ == "__main__":
    evaluator_from_symbols = evaluator(symbols())
    for length in EXPECTED:
        certificate(evaluator_from_symbols, length)
