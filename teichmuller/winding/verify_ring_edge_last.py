"""Endpoint rank checks for ring-edge-last.md. Pure Python, no downloads."""
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import factorial, gcd, prod

from verify_ring_edge_window import histogram
from verify_ring_gap_marks import mobius
from verify_ring_gap_star import make_evaluator


def require(ok, data):
    if not ok:
        raise ArithmeticError(data)


# (1-u) times the slot series, with u counting slack d+2j-4t.
# Tuples: slots, offset, slack, coefficient.
COMMON = ((1, 0, 0, 1), (1, 1, 0, 1), (1, 1, 3, 1),
          (1, 2, 2, 1), (1, 2, 3, 1), (1, 2, 4, 1),
          (2, 2, 1, 1), (2, 2, 2, 1))
ALPHABETS = {
    "G": COMMON + ((1, 3, 4, 1), (1, 3, 5, 1), (1, 3, 6, 2),
                   (2, 3, 3, 2), (2, 3, 4, 1), (2, 3, 5, 1)),
    "S": COMMON + ((1, 2, 5, -1),),  # F without its shifts
}


@cache
def logarithmic(kind, t, j, k):
    """Coefficient of -z d/dz log(1-C), not an enumeration by word length."""
    if t <= 0 or min(j, k) < 0:
        return 0
    total = logarithmic(kind, t, j, k-1)
    for s, offset, slack, value in ALPHABETS[kind]:
        if (t, j, k) == (s, offset, slack):
            total += s*value
        total += value*logarithmic(kind, t-s, j-offset, k-slack)
    return total


def increment(kind, t, j, k):
    divisor = gcd(t, j, k)
    value = sum(mobius(m)*logarithmic(kind, t//m, j//m, k//m)
                for m in range(1, divisor+1) if not divisor % m)
    require(value >= 0 and not value % t, ("Witt", kind, t, j, k, value))
    return value//t


def last(d, j):
    if j == 0 and d < 4:
        return 0
    t = min((d+2*j)//4, d//2)
    return t + 1 - int(t > 1 and 4*t == d+2*j and j in (0, t))


def check_endpoint():
    rows = 0
    for d in range(2, 101):
        for j in range(4):
            expected = histogram(d, j)
            actual = +Counter({t+1: increment("G", t, j, d+2*j-4*t)
                               for t in range(1, d//2+1)})
            require(expected == actual, ("histogram", d, j, expected, actual))
            require(max(actual, default=0) == last(d, j), ("last", d, j))
            rows += 1
            if d == 100:
                print("depth", d, "offset", j, "last two layers",
                      [(p, actual[p]) for p in sorted(actual, reverse=True)[:2]])
    print("PASS: all increments and exact endpoint in", rows, "G cells")

    # Check the predicted degree and leading coefficient on residue classes.
    classes = 0
    for kind in ALPHABETS:
        for j in range(4 if kind == "G" else 9):
            for k in range(9-j):
                if j+k == 0:
                    continue
                g = gcd(j, k)
                period = prod(p for p in range(2, g+1)
                              if not g % p and all(p % q for q in range(2, p)))
                for t in range(5, 5+period):
                    values = [increment(kind, t+i*period, j, k) for i in range(j+k+3)]
                    for _ in range(j+k-1):
                        values = [b-a for a, b in zip(values, values[1:])]
                    require(all(v*factorial(j)*factorial(k)
                                == factorial(j+k-1)*period**(j+k-1) for v in values),
                            ("differences", kind, j, k, t, values))
                    classes += 1
    print("PASS: polynomial leading differences in", classes, "tail classes")


def rank_mod(rows, prime=1000003):
    pivots = {}
    for row in rows:
        for i in range(len(row)):
            v = row[i] % prime
            if not v:
                continue
            if i not in pivots:
                scale = pow(v, -1, prime)
                pivots[i] = [x*scale % prime for x in row]
                break
            row = [(a-v*b) % prime for a, b in zip(row, pivots[i])]
    return len(pivots)


def compositions(n, length):
    if length == 1:
        yield (n,)
    else:
        for first in range(n+1):
            for rest in compositions(n-first, length-1):
                yield (first,)+rest


def tree(word):
    return str(word[0]) if len(word) == 1 else (str(word[0]), tree(word[1:]))


def check_two():
    # Non-cyclic evaluation, no two-site formula in the measured matrices.
    evaluate = make_evaluator({str(i): [(2*i+2, 1)] for i in range(13)}, 0)

    def value(word, y):
        return evaluate(tree(word), tuple((v, 0) for v in y))[0]

    cells = 0
    for d, limit in ((2, 12), (3, 12), (4, 9), (5, 6)):
        for j in range(1, limit+1):
            words = [w for w in compositions(j, d) if w[-2] < w[-1]]
            rows = [[value(w, (1, x)+(0,)*(d-1)) for w in words]
                    for x in range(3, j+6)]
            measured = rank_mod(rows)
            expected = (min(d-1, 3)*j+2)//3
            require(measured == expected, ("two-site rank", d, j, measured, expected))
            cells += 1
            evaluate.cache_clear()
    print("PASS:", cells, "two-site lower ranks from non-cyclic brackets")

    witnesses = {
        4: {(0, 0, 4): 1, (0, 1, 3): 1, (1, 0, 3): -4, (2, 0, 2): 3},
        5: {(0, 0, 5): 3, (0, 1, 4): 6, (1, 0, 4): -11, (1, 1, 3): -11,
            (2, 0, 3): 11},
    }

    # Expand D3=(x-y)(x-z)(y-z)((x+y-z)^2-4xy) in squared edge variables.
    polynomial = Counter({(0, 0, 0): 1})
    for factor in ({(1, 0, 0): 1, (0, 1, 0): -1},
                   {(1, 0, 0): 1, (0, 0, 1): -1},
                   {(0, 1, 0): 1, (0, 0, 1): -1},
                   {(2, 0, 0): 1, (0, 2, 0): 1, (0, 0, 2): 1,
                    (1, 1, 0): -2, (1, 0, 1): -2, (0, 1, 1): -2}):
        updated = Counter()
        for a, v in polynomial.items():
            for b, w in factor.items():
                updated[tuple(x+y for x, y in zip(a, b))] += v*w
        polynomial = updated
    for j in range(6, 13):
        witnesses[j] = {(a+j-5, b, c): v for (a, b, c), v in polynomial.items() if v}
    for j, witness in witnesses.items():
        def read(y):
            return sum(v*value(w, y) for w, v in witness.items())

        for i, k in combinations(range(4), 2):
            for x in range(2*j+7):
                y = tuple(1 if a == i else x if a == k else 0 for a in range(4))
                require(read(y) == 0, ("two-site kernel", j, y))
        observed = read((0, 1, 3, 5))
        expected = ({4: -69672960, 5: -9963233280}[j] if j < 6
                    else 145152000*(25**(j-5)-1))
        require(observed == expected, ("three-site", j, observed, expected))
        evaluate.cache_clear()
    print("PASS: depth 3 exact integer witnesses at offsets 4..12, all six pairs")


@cache
def histories(y):
    """Raw cycle deletions; distances (not squares), equal lists merged."""
    n = len(y)
    if n == 2:
        return Counter({(abs(y[0]-y[1]),): 1}) if y[0] != y[1] else Counter()
    out = Counter()
    for i in range(n):
        k = (i+1) % n
        edge = abs(y[i]-y[k])
        if edge:
            for omitted, sign in ((k, 1), (i, -1)):
                for rest, v in histories(y[:omitted]+y[omitted+1:]).items():
                    out[(edge,)+rest] += sign*v
    return Counter({edges: v for edges, v in out.items() if v})


@cache
def independent_signs(edges):
    # Equal subset sums are equivalent to a non-trivial signed zero sum.
    sums = {0}
    for u in edges:
        if not sums.isdisjoint(v+u for v in sums):
            return False
        sums |= {v+u for v in sums}
    return True


def check_separation():
    cases = 0
    for d in range(2, 7):
        for r in range(2, d+1):
            active = tuple(3**i for i in range(r))
            m = d+1-r
            y = (0,)*m + active
            target = (active[-1],)*m + tuple(active[-1]-v for v in active[:-1])
            maps = histories(y)
            require(maps[target] == 1, ("star", d, r))
            require(independent_signs(target[-r:]), ("star barrier", d, r))
            distances = {v-u for u, v in combinations((0,)+active, 2)}
            b = r*(r+1)//2
            require(len(distances) == b, ("distinct", r))
            require([(x, z) for x, z in product(distances, repeat=2)
                     if x*target[m] == z*target[0]] == [(target[0], target[m])],
                    ("ratio", r))
            require(len(maps) <= min(b**d, 2**(d-2)*factorial(d+1)), ("maps", d, r))
            for support in combinations(range(d+1), r-1):
                sparse = tuple(active[support.index(i)] if i in support else 0
                               for i in range(d+1))
                require(not any(independent_signs(t[-r:]) for t in histories(sparse)),
                        ("low support", d, r, support))
                cases += 1
            histories.cache_clear()
    row = Counter()
    for (a, b, c), s in histories((0, 1, 3, 5)).items():
        x, y, z = a*a, b*b, c*c
        row[x] += s*x*y*z*(x-y)*(x-z)*(y-z)*((x+y-z)**2-4*x*y)
    require(row == Counter({1: -145152000, 25: 145152000}), ("D3", row))
    print("PASS: cyclic deletion and signed barriers for 2 <= r <= d <= 6;",
          cases, "lower-support cases")


if __name__ == "__main__":
    check_endpoint()
    check_two()
    check_separation()
