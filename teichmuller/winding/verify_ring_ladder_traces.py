"""Determinants, trace insertion and direct finite Jacobians; standard library only."""
from functools import lru_cache
from itertools import permutations
from math import comb, prod

from verify_ring_bridge_poles import polynomial, response, mul, require

PRIME = 1000003


def sign(order):
    return (-1)**sum(x > y for i, x in enumerate(order) for y in order[i+1:])


def determinant(rows):
    return sum(sign(order)*prod(rows[i][j] for i, j in enumerate(order))
               for order in permutations(range(len(rows))))


def compressed(n):
    return [[p, -p*int(x == 1), -p*2**(p-1)*int(x == 2),
             1-x**p, 2**p-(x-1)**p-int(x == 1),
             (n-1)*(3**p-(x-2)**p)-int(x == 2)*2**p]
            for p in (2, 4, 6) for x in (1, 2)]


def check_identity():
    require(determinant([[p*2**(p-1), -p, 2**p-1, 3**p-1]
                         for p in (2, 4, 6, 8)]) == -1036800, "one")
    for n in (2, 3):
        require(determinant(compressed(n)) == 3732480*(n-1), "six")
    for x in range(1, 7):
        for y in range(1, 7):
            for weight, value in ((3, 1), (5, x*x+x*y+y*y)):
                k = response([1], polynomial((-x, -y)), weight)
                require(k[1][1] == x*y*(x+y)*value, "two gaps")
    print("PASS: two-gap polynomials, 4 by 4 and 6 by 6 determinants.")


def trace(matrix):
    return sum(row[i] for i, row in enumerate(matrix))


def identity(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def check_insertions():
    def unit(i, j):
        return tuple(tuple(int(a == i and b == j) for b in range(2)) for a in range(2))

    def block(w):
        matrix = response([1], polynomial((-1, -1, -2)), w)
        return tuple(row[1:] for row in matrix[1:])

    e, f = block(3), block(5)
    basis = [identity(2), e, f, mul(e, f)]
    pairs = [(0, 0), (0, 1), (1, 0), (1, 1)]
    seps = [unit(j, k) for (_, j), (k, _) in zip(pairs, pairs[1:])]

    def alternating(terms):
        result = 0
        for order in permutations(range(4)):
            matrix = terms[order[0]]
            for sep, idx in zip(seps, order[1:]):
                matrix = mul(mul(matrix, sep), terms[idx])
            result += sign(order)*matrix[0][1]
        return result

    def inserted(terms, words):
        if not words:
            return alternating(terms)
        return sum(inserted(terms[:i]+[mul(words[0], v)]+terms[i+1:], words[1:])
                   for i, v in enumerate(terms))

    value = alternating(basis)
    require(value == determinant([[v[i][j] for v in basis] for i, j in pairs]) != 0,
            "alternating product")
    words = [mul(e, f), f, e]
    require(inserted(basis, words) == value*prod(2*trace(t) for t in words), "trace insertion")
    print("PASS: nonzero separated alternant and three iterated trace insertions.")


def rank(rows):
    pivots = {}
    for row in rows:
        v = [x % PRIME for x in row]
        while any(v):
            j = next(i for i, x in enumerate(v) if x)
            if j not in pivots:
                pivots[j] = [x*pow(v[j], -1, PRIME) % PRIME for x in v]
                break
            v = [(x-v[j]*y) % PRIME for x, y in zip(v, pivots[j])]
    return len(pivots)


def check_jacobian(m, shifted):
    n = m-1
    slopes = [1, 7, 3, 11, 19][:m]
    offsets = [4, 2, 15, 20, 33][:m] if shifted else []
    point = slopes+offsets

    @lru_cache(None)
    def block(args, w):
        a = args[:m]
        b = args[m:] if shifted else [0]*m
        data = response(polynomial(b), polynomial([y-x for x, y in zip(a, b)]), w)
        return tuple(tuple(x.numerator*pow(x.denominator, -1, PRIME) % PRIME
                           for x in row[1:]) for row in data[1:])

    gradients = []
    for w in ([3, 5] if not shifted else [3, 5, 7, 9] if n == 1 else [3, 5, 7]):
        start = block(tuple(point), w)
        # Entry degrees at most w+n-1, so interpolation recovers exact derivatives.
        degree = w+n-1
        weights = [(-1)**(j+1)*comb(degree, j)*pow(j, -1, PRIME) % PRIME
                   for j in range(1, degree+1)]
        derivatives = []
        for k in range(len(point)):
            samples = [block(tuple(point[:k]+[point[k]+j]+point[k+1:]), w)
                       for j in range(1, degree+1)]
            derivatives.append([[sum(c*(a[i][j]-start[i][j])
                                     for a, c in zip(samples, weights)) % PRIME
                                 for j in range(n)] for i in range(n)])
        power = identity(n)
        for r in range(1, 1+(n if shifted or w == 3 else 1)):
            gradients.append([r*trace(mul(power, v)) for v in derivatives])
            power = mul(power, start)
    got = rank(gradients)
    require(got == len(point), ("Jacobian", m, shifted, got))
    print("PASS: direct gap Jacobian modulo", PRIME, "m", m, "shifts", shifted, "rank", got)


if __name__ == "__main__":
    check_identity()
    check_insertions()
    for number in range(2, 6):
        for use_shifts in (False, True):
            check_jacobian(number, use_shifts)
