"""Finite certificates for ring-edge-relations.md, standard library only.

Rebuild the quadratic relations over Q.  Work mod a prime only for lower
bounds on ranks of the two *formal* module maps; the two upper bounds are
cofactor identities over Q.  No motivic ranks in higher depths are used.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, gcd, isqrt, lcm


def require(condition, data):
    if not condition:
        raise ArithmeticError(data)


def multiplicity(offset):
    """Number of pairs p,q >= 0 such that 2p+3q=offset."""
    return sum((offset - 3*q) % 2 == 0 for q in range(offset//3 + 1))


def bracket_polynomial(a, b):
    """Coefficients in increasing degree, for the specialization (1,z,0)."""
    n, m = 2*a + 2, 2*b + 2
    result = [0] * (n + m + 1)
    for k in range(n + 1):
        term = (-1)**k * comb(n, k)
        result[k] += term
        result[m + k] -= term
    for k in range(m + 1):
        term = (-1)**k * comb(m, k)
        result[k] -= term
        result[n + k] += term
    result[n] -= 1
    result[m] += 1
    for z in range(n + m + 1):
        value = 0
        for coefficient in reversed(result):
            value = z*value + coefficient
        expected = ((1-z)**n * (1-z**m) + z**n * ((1-z)**m - 1)
                    + z**m - (1-z)**m)
        require(value == expected, ("bracket polynomial", a, b, z))
    return result


@cache
def relations(offset):
    """Nullspace with primitive integral columns, increasing leading index."""
    count = (offset + 1)//2
    columns = [bracket_polynomial(i, offset-i) for i in range(count)]
    pivots = {}
    result = []
    for i in reversed(range(count)):
        vector = columns[i] + [int(i == k) for k in range(count)]
        for pivot in sorted(pivots):
            if vector[pivot]:
                vector = [a - vector[pivot]*b for a, b in zip(vector, pivots[pivot])]
        for pivot, value in enumerate(vector[:-count]):
            if value:
                pivots[pivot] = [Fraction(a, value) for a in vector]
                break
        else:
            coefficients = vector[-count:]
            scale = lcm(*(a.denominator for a in coefficients))
            relation = tuple((k, offset-k, int(scale*a))
                             for k, a in enumerate(coefficients) if a)
            require(relation[0][0] == i and relation[0][2] > 0 and
                    gcd(*(c for _, _, c in relation)) == 1, ("primitive", relation))
            require(all(sum(c*columns[k][r] for k, _, c in relation) == 0
                        for r in range(len(columns[i]))), ("relation", relation))
            result.append(relation)
    require(len(result) == multiplicity(offset-3), ("dimension", offset, len(result)))
    return tuple(reversed(result))


@cache
def partitions(total, minimum=1):
    if total == 0:
        return ((),)
    return tuple((a,) + rest for a in range(minimum, total+1)
                 for rest in partitions(total-a, a))


def core_checks():
    """Independent counts by the leaf rule and by 1-x-H P_B."""
    require(relations(3) == (((0, 3, 1), (1, 2, -3)),), "R3")
    require(relations(5) == (((0, 5, 2), (1, 4, -7), (2, 3, 11)),), "R5")
    for offset in range(1, 9):
        ordinary = Counter()
        marked = Counter()
        expected = Counter()
        for parts in partitions(offset):
            ordinary[len(parts)] += len(set(parts))-1
            if set(parts) <= {1, 2, 4}:
                ordinary[len(parts)+1] += 1
        if offset == 8:
            ordinary[3] -= 1  # 2 t_5 R_3 - t_3 R_5
        for s in range(offset+1):
            for parts in partitions(offset-s):
                length = len(parts)
                marked[length+4] += multiplicity(s)
                expected[length] -= int(s == 0)
                expected[length+1] += 1
                expected[length+2] -= multiplicity(s-3)
                expected[length+4] += multiplicity(s)
        require(ordinary + marked == expected, ("core series", offset))
        if offset >= 5:
            print("cores", offset, sum(ordinary.values()), "+", sum(marked.values()),
                  "by depth", [expected[d] for d in range(2, offset+5)])


def cofactor_columns(projected):
    """Each column is a list of triples (row, variable, coefficient)."""
    last = 12 if projected else 13
    size = 11 if projected else 13
    columns = []
    weights = []
    for s in range(3, last+1):
        for relation in relations(s):
            if s == last and relation[0][0] != (0 if projected else 1):
                continue
            terms = []
            for a, b, c in relation:
                terms.append((a, b, c))
                if a or not projected:
                    terms.append((b, a, -c))
            require(all(i < size and i+k == s for i, k, _ in terms), ("support", s))
            columns.append(terms)
            weights.append(s)
    offset = sum(weights) - sum(range(size))
    require(len(columns) == size and offset == (36 if projected else 38),
            ("cofactor degree", weights))
    return columns


def determinant(rows):
    rows = [list(map(Fraction, row)) for row in rows]
    answer = Fraction(1)
    for k in range(len(rows)):
        pivot = next((i for i in range(k, len(rows)) if rows[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            rows[k], rows[pivot] = rows[pivot], rows[k]
            answer = -answer
        answer *= rows[k][k]
        for i in range(k+1, len(rows)):
            if rows[i][k]:
                factor = rows[i][k] / rows[k][k]
                rows[i] = [a - factor*b for a, b in zip(rows[i], rows[k])]
    require(answer.denominator == 1, ("integrality", answer))
    return answer.numerator


def check_minor(projected, values, omit, expected):
    columns = cofactor_columns(projected)
    size = len(columns)
    rows = [[0]*size for _ in range(size)]
    for j, terms in enumerate(columns):
        for i, k, coefficient in terms:
            rows[i][j] += values[k]*coefficient
    require(all(sum(values[i]*rows[i][j] for i in range(size)) == 0
                for j in range(size)), "left kernel")
    minor = determinant([row[1:] for i, row in enumerate(rows) if i != omit])
    require(values[omit] == 1 and minor == expected, ("minor", omit, minor))
    print("minor", "D+" if projected else "D", "omit", omit, 0, minor)


def sparse_columns(offset, depth, projected):
    """Keys are (ascending monomial tuple, coordinate); no field reduction."""
    for s in range(3, offset+1):
        basis = relations(s)
        if not basis:
            continue
        for parts in partitions(offset-s):
            padding = depth - 2 - len(parts)
            if padding < 0 or (projected and padding):
                continue
            multiplier = (0,)*padding + parts
            for relation in basis:
                column = {}
                # Within one relation all endpoints are distinct (a+b=s).
                for a, b, c in relation:
                    column[tuple(sorted(multiplier + (b,))), a] = c
                    if a or not projected:
                        column[tuple(sorted(multiplier + (a,))), b] = -c
                yield column


def column_rank(offset, depth, projected, prime):
    """Sparse Gaussian elimination. Lex order on the monomial first limits fill."""
    def source():
        return sparse_columns(offset, depth, projected)

    row_ids = {key: i for i, key in enumerate(sorted({k for col in source() for k in col}))}
    pivots = {}
    count = 0
    for column in source():
        count += 1
        vector = {row_ids[k]: c % prime for k, c in column.items() if c % prime}
        while vector:
            pivot = max(vector)
            coefficient = vector.pop(pivot)
            if pivot not in pivots:
                scale = pow(coefficient, -1, prime)
                pivots[pivot] = {i: value*scale % prime for i, value in vector.items()}
                break
            for i, value in pivots[pivot].items():
                new = (vector.get(i, 0) - coefficient*value) % prime
                if new:
                    vector[i] = new
                else:
                    vector.pop(i, None)
    return count, len(pivots)


def rank_checks(prime):
    require(prime > 2 and all(prime % k for k in range(2, isqrt(prime)+1)), "prime")
    for offset, first, last, total, exception in (
            (36, 2, 35, 61428, 11), (38, 14, 37, 23854, None)):
        columns = rank = 0
        for depth in range(first, last+1):
            count, found = column_rank(offset, depth, True, prime)
            require(count-found == int(depth == exception), ("D+", offset, depth, count, found))
            if depth == exception:
                require(count == 6090, ("exceptional block", count))
                print("D+", offset, depth, "columns/rank", count, found)
            columns += count
            rank += found
        require(columns == total, ("D+ total", offset, columns))
        print("D+", offset, (first, last), "columns/rank", columns, rank, flush=True)
    count, found = column_rank(38, 13, False, prime)
    require((count, found) == (70208, 70207), ("D", 38, 13, count, found))
    print("D", 38, 13, "columns/rank", count, found)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--prime", type=int, default=1000003)
    args = parser.parse_args()
    count = sum(len(relations(s)) for s in range(1, 39))
    require(count == 120, ("quadratics", count))
    print("quadratics through offset 38:", count)
    core_checks()
    check_minor(True, [0, 0] + [1]*11, 2, 1389632292579041280)
    check_minor(False, [1, 0] + [1]*12, 0, -603312455171835501281280)
    check_minor(False, [0, 1] + [1]*12, 1, -13166671804124626944)
    rank_checks(args.prime)
    print("verified modulo", args.prime)


if __name__ == "__main__":
    main()
