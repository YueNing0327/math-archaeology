"""Rank-four chord tests. Python 3.11+, standard library. See four.md.

Input: JSON square matrix of distances (or squared distances with --squared).
All tests are exact for rationals. A null 'exact' field means unresolved.
"""
import argparse
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path


def squared_table(table, squared=False):
    if not isinstance(table, list) or not table:
        raise ValueError("Expected a nonempty square distance table.")
    n = len(table)
    if any(not isinstance(row, list) or len(row) != n for row in table):
        raise ValueError("Each row must have the same length as the table.")
    if any(not isinstance(x, (int, str, Q)) or isinstance(x, bool)
           for row in table for x in row):
        raise ValueError("Use integers, exact decimals or fraction strings.")
    rows = [[Q(x) for x in row] for row in table]
    for i in range(n):
        if rows[i][i]:
            raise ValueError("Diagonal entries must vanish.")
        for j in range(i):
            if rows[i][j] <= 0 or rows[i][j] != rows[j][i]:
                raise ValueError("Distances must be symmetric and positive off diagonal.")
    return rows if squared else [[x*x for x in row] for row in rows]


def dot(D, origin, i, j):
    return (D[origin][i]+D[origin][j]-D[i][j])/2


def gram_dimension(D, *, quadratic=False):
    """Exact Gram rank, or None for indefinite input.

    For Euclidean data the optional lift is the Gram matrix of
    (1, x_i) tensor (1, x_i), including the row for the origin.
    """
    n = len(D)
    gram = [[dot(D, 0, i, j) for j in range(n)] for i in range(n)]
    if quadratic:
        gram = [[(1+x)**2 for x in row] for row in gram]
    rank = 0
    for i in range(n):
        pivot = gram[i][i]
        if pivot < 0:
            return None
        if not pivot:
            if any(gram[i][j] for j in range(i+1, n)):
                return None
            continue
        rank += 1
        for k in range(i+1, n):
            factor = gram[k][i]/pivot
            if factor:
                for j in range(i+1, n):
                    gram[k][j] -= factor*gram[i][j]
    return rank


def on_line(D, a, b, c):
    return dot(D, a, b, c)**2 == D[a][b]*D[a][c]


def on_plane(D, a, b, c, x):
    """Use only after checking that a,b,c are not collinear."""
    p, q, r = D[a][b], D[a][c], D[a][x]
    u, v, w = dot(D, a, b, c), dot(D, a, b, x), dot(D, a, c, x)
    return p*q*r + 2*u*v*w == p*w*w + q*v*v + r*u*u


def arms(D, points):
    """For a five-point plane, return the common endpoint and its ray pairs."""
    def ray(o, a, b):
        return on_line(D, o, a, b) and dot(D, o, a, b) > 0

    for o in points:
        rest = [i for i in points if i != o]
        for j in rest[1:]:
            a = rest[0]
            b, c = [x for x in rest if x not in (a, j)]
            if ray(o, a, j) and ray(o, b, c):
                return {"endpoint": o, "rays": [(a, j), (b, c)]}
    return None


def classify(table, squared=False):
    D = squared_table(table, squared)
    n = len(D)
    k = gram_dimension(D)

    def result(exact, reason, **details):
        return dict(euclidean_dimension=k, approximable=k is not None,
                    exact=exact, reason=reason, **details)

    if k is None:
        return result(False, "indefinite Gram matrix")
    if k == n-1:
        return result(True, "affinely independent")
    if k == 3 and n > 10:
        return result(False, "more than ten points in affine dimension three")
    if k == 4 and n > 12:
        return result(False, "more than twelve points in affine dimension four")
    if k == 5 and n > 21:
        return result(False, "more than 21 points in affine dimension five")
    if n > 3**k:
        return result(False, "more than 3^k points in an affine k-flat")
    if k == 1:
        return result(True, "three collinear points")
    if k == 2 and n > 5:
        return result(False, "more than five coplanar points")
    # A three-flat with >=8 points must come from the complete sextic
    # configuration. An input is allowed to contain only 8 or 9 of its 10.
    sextic = k == 3 and n >= 8
    for a, b in combinations(range(n), 2):
        line = [x for x in range(n) if on_line(D, a, b, x)]
        if len(line) >= 4:
            return result(False, "four collinear points", indices=line[:4])
        if sextic and len(line) == 3:
            return result(False, "three collinear points exclude a sextic core", indices=line)
    if k == 2 and n == 4:
        return result(True, "four planar points not all collinear")
    if k == 2:
        pair = arms(D, range(n))
        if pair:
            return result(True, "two rays with common endpoint", **pair)
        return result(False, "five points do not have the required two rays")
    has_four_coplanar = False
    for a, b, c in combinations(range(n), 3):
        if on_line(D, a, b, c):
            continue
        plane = [i for i in range(n) if on_plane(D, a, b, c, i)]
        if len(plane) >= 4:
            has_four_coplanar = True
        if len(plane) > 5 or (len(plane) == 5 and not arms(D, plane)):
            return result(False, "forbidden coplanar subset", indices=plane[:6])
    if sextic and not has_four_coplanar:
        return result(False, "every eight sextic points include four coplanar points")
    # abstract.md: arbitrary interpolation by quadratics holds through k=5.
    # Do not extend this test to k=6 (e.g. 35 points in the octic fibre).
    if k <= 5:
        rank = gram_dimension(D, quadratic=True)
        if rank < n:
            return result(False, "quadratic interpolation rank deficient", quadratic_rank=rank)
    return result(None, "higher-dimensional affine dependencies: no decision")


def verify():
    def points(*vectors):
        return [[sum((x-y)**2 for x, y in zip(a, b)) for a in vectors] for b in vectors]

    positive = [
        [(0, 0), (2, 0), (1, 0)],
        [(0, 0), (1, 0), (1, 1), (0, 1)],
        [(0, 0), (2, 0), (1, 0), (-3, 1)],
        [(0, 0), (1, 0), (2, 0), (2, 3), (8, 12)],
    ]
    negative = [
        [(i, 0) for i in range(4)],
        [(0, 0), (0, 1), (0, -1), (1, 0), (-1, 0)],
        [(i, i*i) for i in range(5)],
        [(i, i*i) for i in range(6)],
        [(i, i*i, 0) for i in range(5)]+[(0, 0, 1)],
    ]
    from itertools import permutations
    tests = 0
    for expected, examples in [(True, positive), (False, negative)]:
        for config in examples:
            for ordered in permutations(config):
                answer = classify(points(*ordered), True)
                assert answer["exact"] is expected and answer["approximable"]
                tests += 1
    print(f"Exact cases, obstructions and permutations: {tests}.")
    uncertain = points((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1))
    assert classify(uncertain, True)["exact"] is None
    for n in range(2, 11):
        complete = [[int(i != j) for j in range(n)] for i in range(n)]
        assert classify(complete)["exact"]
        star = [[0 if i == j else (1 if not (i and j) else 2) for j in range(n)] for i in range(n)]
        assert classify(star)["approximable"] == (n <= 3)
    print("Complete graphs and stars checked through n=10; unresolved case preserved.")

    def blocked(config, phrase):
        answer = classify(points(*config), True)
        assert answer["exact"] is False and answer["approximable"], answer
        assert phrase in answer["reason"], answer
        return answer

    def moment(k, n):
        return [tuple(t**i for i in range(1, k+1)) for t in range(n)]

    blocked(moment(3, 11), "ten points")
    blocked(moment(4, 13), "twelve points")
    blocked(moment(5, 22), "21 points")
    blocked(moment(3, 8), "four coplanar")
    line = [(0, 0, 0), (1, 0, 0), (2, 0, 0)]+moment(3, 6)[1:]
    assert blocked(line, "three collinear")["indices"] == [0, 1, 2]
    # The alternating sum on the cube annihilates every quadratic. Adding
    # independent apices increases both the dimension and the rank by one.
    from itertools import product
    cube = list(product((0, 1), repeat=3))
    for k in range(3, 6):
        config = [v+(0,)*(k-3) for v in cube]
        config += [tuple(int(i == j) for j in range(k)) for i in range(3, k)]
        answer = blocked(config, "quadratic interpolation")
        assert answer["quadratic_rank"] == len(config)-1
    print("Dimension bounds, sextic incidences and quadratic obstructions passed.")

    # Genuine configurations must survive all necessary conditions, including
    # every partial sextic table. Passing is not a sufficiency certificate.
    if __package__:
        from . import abstract
    else:
        import abstract

    def examples(roots):
        for part, _, x, y in abstract.splittings(roots):
            if 0 in part:
                yield part, abstract.flatten(abstract.twice_symmetric(x, y))

    sextic = [v for _, v in examples(range(1, 7))]
    count = 0
    for n in (8, 9, 10):
        for chosen in combinations(sextic, n):
            answer = classify(points(*chosen), True)
            assert answer["euclidean_dimension"] == 3 and answer["exact"] is None
            count += 1
    octic = list(examples((-4, -3, -2, -1, 1, 2, 3, 4)))
    even = [v for _, v in octic if not any(v[1::2])]
    same = [v for part, v in octic if 1 in part]
    for k, config in ((4, even), (5, same)):
        answer = classify(points(*config), True)
        assert answer["euclidean_dimension"] == k and answer["exact"] is None
    full = squared_table(points(*(v for _, v in octic)), True)
    assert gram_dimension(full) == 6 and gram_dimension(full, quadratic=True) == 28
    print(f"No false rejection on {count} partial/full sextic tables or the 4D/5D octic examples.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path, help="JSON square array; fractions may be strings")
    parser.add_argument("--squared", action="store_true", help="Input entries are squared lengths")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O.")
    if not args.table:
        verify()
        return
    try:
        table = json.loads(args.table.read_text("utf-8-sig"), parse_float=Q)
        print(json.dumps(classify(table, args.squared), indent=2))
    except (OSError, TypeError, ValueError, ArithmeticError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
