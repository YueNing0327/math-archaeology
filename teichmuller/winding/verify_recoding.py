"""Exact independent row/column encodings for recoding.md.

Python 3.11+, standard library only. No arguments: verify the examples.
Optional: python -B verify_recoding.py --table '[[0,2],[2,2]]'
The physical exclusions use the analytic necessary bound in the note.
This program does not decide the original PDE in a half-integer window.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations, count, product
from json import loads
from math import ceil, gcd, isqrt, prod


HALF = Q(1, 2)


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def validate(table):
    if not (isinstance(table, (tuple, list)) and table
            and all(isinstance(row, (tuple, list)) and row
                    and len(row) == len(table[0]) for row in table)
            and all(type(x) is int and x >= 0 for row in table for x in row)):
        raise ValueError("expected a nonempty rectangular table of nonnegative integers")


def factors(vertices, edges, strict):
    """Solve z[v] <= weight*z[u], or all strict. Return None on failure.

    Starting all distances at one is equivalent to adding a free source.
    The first pass detects products <1. When strict, a directed cycle in
    the tight-edge graph is precisely the remaining obstruction (=1).
    """
    z = [Q(1)]*vertices
    for _ in range(vertices):
        changed = False
        for u, v, weight in edges:
            candidate = z[u]*weight
            if candidate < z[v]:
                z[v] = candidate
                changed = True
        if not changed:
            break
    else:
        return None
    if not strict:
        return z

    tight = []
    slack = Q(1)
    for u, v, weight in edges:
        ratio = z[u]*weight/z[v]
        if ratio == 1:
            tight.append((u, v))
        else:
            slack = min(slack, ratio-1)
    rank = [0]*vertices
    for _ in range(vertices):
        changed = False
        for u, v in tight:
            if rank[u] <= rank[v]:
                rank[u] = rank[v]+1
                changed = True
        if not changed:
            break
    else:
        return None
    # Decrease ranks along tight arrows, preserving strict slack elsewhere.
    step = slack/(vertices+1)
    z = [value*(1+step*k) for value, k in zip(z, rank)]
    require(all(z[v] < z[u]*w for u, v, w in edges), "strict perturbation")
    return z


def error(table, rows, columns):
    return max(abs(a/v-target) for a, row in zip(rows, table)
               for v, target in zip(columns, row))


def check_board(table, rows, columns, height):
    require(height >= 2 and len(rows) == len(table)
            and len(columns) == len(table[0]), "board size")
    require(0 < min(rows) and max(rows) <= Q(1, 512), "row bounds")
    require(Q(1, 1024*height**2) <= min(columns)
            and max(columns) <= Q(1, 250), "column bounds")
    require(error(table, rows, columns) <= HALF-Q(1, 8*height),
            "physical sufficient margin")


def encoding(table, radius=HALF, *, strict=True, height=None):
    """Exact row and column witnesses. A fixed H uses the closed safe cells."""
    validate(table)
    if height is not None:
        require(type(height) is int and height >= 2, "H must be an integer >= 2")
        radius, strict = HALF-Q(1, 8*height), False
    require(radius > 0, "positive radius")
    nr, nc = len(table), len(table[0])
    edges = []
    for i, row in enumerate(table):
        for j, target in enumerate(row):
            edges.append((nr+j, i, target+radius))
            if target > radius:
                edges.append((i, nr+j, Q(1)/(target-radius)))
    anchor = nr+nc
    if height is not None:
        edges.extend((anchor, i, Q(1, 512)) for i in range(nr))
        for j in range(nc):
            edges.extend(((anchor, nr+j, Q(1, 250)),
                          (nr+j, anchor, Q(1024*height**2))))
    z = factors(anchor+int(height is not None), edges, strict)
    if z is None:
        return None
    if height is not None:
        z = [value/z[anchor] for value in z]
    rows, columns = z[:nr], z[nr:anchor]
    worst = error(table, rows, columns)
    require(worst < radius if strict else worst <= radius, "encoding check")
    if height is not None:
        check_board(table, rows, columns, height)
    return rows, columns


def fit_board(table, rows, columns):
    """Scale one strict rational encoding to the rectangle of multiplier.md."""
    margin = HALF-error(table, rows, columns)
    require(margin > 0, "strict input for scaling")
    scale = min(Q(1, 512)/max(rows), Q(1, 250)/max(columns))
    a = [value*scale for value in rows]
    v = [value*scale for value in columns]
    height = max(2, ceil(Q(1, 8)/margin), 1+isqrt(Q(1, 1024)//min(v)))
    check_board(table, a, v, height)
    return height, a, v


def relaxed_radius(table):
    """Necessary closed tolerance, uniformly over all allowable board sizes."""
    largest = max(1, max(map(max, table)))
    return HALF+min(Q(1, 16384), Q(1, 2048*largest))


def report(table):
    solution = encoding(table)
    if solution is not None:
        height, a, v = fit_board(table, *solution)
        print("STRICT: rational encoding on a board with H =", height)
        print("a =", ", ".join(map(str, a)))
        print("v =", ", ".join(map(str, v)))
    elif encoding(table, relaxed_radius(table), strict=False) is None:
        print("EXCLUDED: impossible even under the enlarged necessary bound.")
    else:
        print("NO STRICT ENCODING: physical half-integer window not decided.")


def delete_vertex(table, deleted):
    """Vertices around the cycle are row 0, column 0, row 1, column 1, ..."""
    return [[x for j, x in enumerate(row) if 2*j+1 != deleted]
            for i, row in enumerate(table) if 2*i != deleted]


def physical_margins():
    """Scalar part of the unguarded necessary bound in recoding.md, section 3."""
    h = 2
    # q <= H^(-128), s <= H. These bounds decrease for H >= 2.
    max_eta = Q(1, 4096*h**2)
    max_h2_delta = Q(10**6*2**17, h**119)
    min_h2_l_eta_v = Q(2**17, 4096*1024)
    require(max_h2_delta < Q(1, 10**20) and min_h2_l_eta_v == Q(1, 32)
            and 100*max_h2_delta < min_h2_l_eta_v, "inward reference shift")
    k, b = 16, Q(5, 256)
    lo, hi = -Q(1, 1000), Q(1, 512)
    u_min = (HALF/2-b/2-hi)/(k-HALF)
    u_max = (HALF/2-b/2-lo)/(k-HALF)
    require(Q(31, 2048) < u_min <= u_max < Q(1, 64)
            and Q(10, 1024) < b+lo-u_max/2
            and b+hi-u_min/2 < Q(57, 4096) < u_min, "first input gate")
    require(max_eta < Q(1, 4) and (1+max_eta)/250 < Q(".005")
            and k-HALF-Q(1, 4) == Q(61, 4)
            and 2*hi+Q(k, 250) < Q(".068"), "reference leaf slack")
    require(20000+10240+6144 < 40000 < 10**6*h*h
            and HALF-Q(8192, h**126) > Q(1, 3) > 3*max_h2_delta,
            "model slack and last-digit comparison")
    print("PASS: unguarded scalar margins, conditional on the circle estimates.")


def small_tests():
    # Independent direct products vs the graph test, including zero entries
    # and equality obstructions. A 2x2 table has only one nontrivial square.
    for a, b, c, d in product(range(4), repeat=4):
        table = ((a, b), (c, d))
        differences = [max(0, 2*x-1)*max(0, 2*y-1)-(2*z+1)*(2*w+1)
                       for x, y, z, w in ((a, d, b, c), (b, c, a, d))]
        require((encoding(table) is not None) == (max(differences) < 0),
                ("strict square", table))
        require((encoding(table, strict=False) is not None) == (max(differences) <= 0),
                ("closed square", table))
    print("PASS: all 256 two-by-two tables over 0..3, strict and closed.")
    require(encoding([[8]], height=2) and encoding([[9]], height=2) is None,
            "H=2 endpoint")
    boundary = [[1, 1], [1, 5]]
    require(encoding(boundary) is None and encoding(boundary, strict=False),
            "a unit-product cycle is not a strict obstruction to closed cells")
    require(encoding(boundary, relaxed_radius(boundary), strict=False),
            "boundary example must not be classified as physically impossible")
    print("PASS: fixed H=2 caps and the exactly tied square.")
    examples = (
        [[0, 2], [2, 2]],
        [[0, 2], [2, 3]],
        [[1, 2, 4], [2, 5, 6], [4, 6, 8]],
    )
    for table in examples:
        require(encoding(table) is None, "no strict solution")
        require(encoding(table, relaxed_radius(table), strict=False) is None,
                "physical exclusion")
        for deleted in range(2*len(table)):
            reduced = delete_vertex(table, deleted)
            witness = encoding(reduced)
            require(witness is not None, ("proper subtable", deleted))
            fit_board(reduced, *witness)
        print("PASS: excluded even on the real board; all proper subtables fit:", table)
    table = examples[-1]
    expected = [(Q(9, 5), Q(13, 7)), (Q(7, 3), Q(17, 7)), (Q(7, 5), Q(13, 9))]
    for (top, bottom), interval in zip(combinations(table, 2), expected):
        lo = max((y-HALF)/(x+HALF) for x, y in zip(top, bottom))
        hi = min((y+HALF)/(x-HALF) for x, y in zip(top, bottom))
        require((lo, hi) == interval and lo < hi, "three row-pair windows")


def odd_primes(size):
    primes = []
    for value in count(3, 2):
        if all(value % p for p in primes if p*p <= value):
            primes.append(value)
            if len(primes) == size:
                return primes


def long_cycle(size):
    """Construct and verify a full cycle and every one-row/column deletion."""
    require(size >= 2, "cycle size")
    primes = odd_primes(size)
    largest = primes[-1]
    base = 8*size*largest**3+1
    while gcd(base, prod(primes)) != 1:
        base += 2
    a = [Q(base**(2+int(i == 0)), 2*p) for i, p in enumerate(primes)]
    v = [Q(1, base**int(j == 0)*p*primes[(j+1) % size])
         for j, p in enumerate(primes)]
    z = [[x/y for y in v] for x in a]
    table = []
    for i, row in enumerate(z):
        targets = []
        for j, x in enumerate(row):
            require(x > size, "entry lower bound")
            if i == j:
                target = x+HALF+int(i == 0)
            elif i == (j+1) % size:
                target = x-HALF
            else:
                target = (x+HALF)//1
                require(abs(x-target) <= HALF-Q(1, largest), "off-cycle margin")
            require(target.denominator == 1 and target > 0, "integer output")
            targets.append(int(target))
        table.append(targets)
    rows = sorted(range(size), key=a.__getitem__)
    cols = sorted(range(size), key=v.__getitem__, reverse=True)
    sorted_table = [[table[i][j] for j in cols] for i in rows]
    for line in (*sorted_table, *zip(*sorted_table)):
        require(all(x < y for x, y in zip(line, line[1:])), "strict monotonicity")
    require(table[0][0] == max(map(max, table)), "dominant corner")
    require(prod(z[j][j] for j in range(size)) ==
            prod(z[(j+1) % size][j] for j in range(size)), "unperturbed equality")
    radius = relaxed_radius(table)
    lower = prod(table[j][j]-radius for j in range(size))
    upper = prod(table[(j+1) % size][j]+radius for j in range(size))
    require(lower > upper, "obstruction survives the enlarged tolerance")
    require(encoding(sorted_table, radius, strict=False) is None,
            "graph exclusion after sorting")

    step = Q(3, 2)/z[0][0]
    for deleted in range(2*size):
        # Edges point from vertex t to t+1 modulo 2*size. On the open
        # path after deletion the integer rank drops by one on each edge.
        def rank(t):
            return (deleted-t) % (2*size)

        reduced = delete_vertex(table, deleted)
        x = [value*(1+step*rank(2*i)) for i, value in enumerate(a)
             if 2*i != deleted]
        y = [value*(1+step*rank(2*j+1)) for j, value in enumerate(v)
             if 2*j+1 != deleted]
        fit_board(reduced, x, y)
    print(f"PASS: {size}x{size}, base={base}, physical obstruction, "
          f"{2*size} explicit deletion witnesses.")


def main():
    parser = ArgumentParser(description=__doc__)
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--table", help="JSON table, e.g. [[1,2],[2,4]]")
    selection.add_argument("--size", type=int, help="test one cycle of size >=2")
    args = parser.parse_args()
    if args.table is not None:
        try:
            table = loads(args.table)
            validate(table)
        except ValueError as exc:
            parser.error(str(exc))
        report(table)
        return
    if args.size is not None:
        if args.size < 2:
            parser.error("--size must be >=2")
        long_cycle(args.size)
        return
    physical_margins()
    small_tests()
    for size in (2, 3, 4, 6, 9, 12):
        long_cycle(size)


if __name__ == "__main__":
    main()
