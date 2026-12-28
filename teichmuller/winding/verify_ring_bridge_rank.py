"""Exact evaluations of low-depth jets on mixed G_W (ring-bridge-rank.md)."""
from fractions import Fraction as Q
from functools import cache
from itertools import product, combinations
from math import comb, prod

from verify_ring_edge_span import encode
from verify_ring_slope_upper import lifts, dimensions, require


@cache
def data(n):
    b, c, _ = lifts(n)
    return b, c


@cache
def evaluate(seq, y):
    d = len(y)-1
    if len(seq) > d:
        return Q(0)
    if len(seq) == 1:
        n = seq[0]
        if d == 1:
            return Q((y[1]-y[0])**(n-1))
        require(d in (2, 3), ("missing lift", seq, d))
        b, c = data(n)
        x, t = y[1]-y[0], y[2]-y[0]
        if d == 2:
            return sum(v*x**i*t**(n-2-i) for i, v in enumerate(b))
        z = y[3]-y[0]
        return sum(v*x**i*t**j*z**(n-3-i-j) for (i, j), v in c.items())

    def action(a, b, r):
        return (evaluate(a, y[:r+1])*evaluate(b, y[:1]+y[r+1:])
                +sum(evaluate(a, y[i:i+r+1])*
                     (evaluate(b, y[:i+1]+y[i+r+1:])-evaluate(b, y[:i]+y[i+r:]))
                     for i in range(1, d-r+1)))
    a, b = seq[:1], seq[1:]
    return sum(action(a, b, r)-action(b, a, d-r) for r in range(1, d-len(b)+1))


def odd_sequences(w):
    if w == 0:
        yield ()
    for n in range(3, w+1, 2):
        for rest in odd_sequences(w-n):
            yield (n,)+rest


def row(seq, d, x, y, a, b):
    value = 0
    for p in product((0, 1), repeat=d):
        z = (0,)+tuple((x, y)[i] for i in p)
        value += (-1)**p[-1]*a**p[:-1].count(0)*b**p[:-1].count(1)*evaluate(seq, z)
    return value


def eliminate(table):
    pivots = {}
    for w in table.values():
        v = list(w)
        for i, t in enumerate(v):
            if t:
                if i not in pivots:
                    pivots[i] = [Q(x, t) for x in v]
                    break
                v[i:] = [x-t*y for x, y in zip(v[i:], pivots[i][i:])]
    return sorted(pivots)


@cache
def binary(seq, w):
    if len(seq) == 1:
        require(sum(w) == 1 and len(w) == seq[0], ("depth", w))
        j = w.index(1)
        return (-1)**j*comb(len(w)-1, j)
    a = seq[0]
    value = 0
    for keep, n in enumerate((a, len(w)-a)):
        for i in range(len(w)-n+1):
            sl, rest = w[i:i+n], w[:i]+w[i+n:]
            first, second = ((sl, rest) if not keep else (rest, sl))
            if sum(first) != 1:
                continue
            left = w[i-1] if i else 0
            right = w[i+n] if i+n < len(w) else 1
            factor = right-left if not keep else left-right
            value += factor*binary(seq[:1], first)*binary(seq[1:], second)
    return value


POINTS = ((1, 3, 1, 1), (1, 4, 1, 2), (1, 5, 1, 3), (1, 6, 2, 3), (3, 8, -1, 2))


def verify():
    dims = dimensions(19)
    for w in range(3, 20):
        lo = 2+w%2
        seqs = [s for s in odd_sequences(w) if len(s) > 1 and s[-1] > s[-2]]
        table = {s: [row(s, d, *pt) for d in (lo, lo+2) for pt in POINTS] for s in seqs}
        columns = eliminate(table)
        if w%2 and w <= 15:
            # Every solution of the depth-three lift equations comes
            # from a genuine motivic lift by this dimension comparison.
            require(sum(i < 5 for i in columns) == lifts(w)[2], ("depth 3", w))
        rank = len(columns)+w%2
        if w == 18:
            # ad_3 twice applied to the weight-12 depth-four generator.
            def six(d):
                return row((3, 3, 3, 9), d, *POINTS[0])-3*row((3, 3, 5, 7), d, *POINTS[0])
            require(all(row((3, 3, 3, 9), 4, *pt) == 3*row((3, 3, 5, 7), 4, *pt)
                        for pt in POINTS), "depth-four cancellation")
            require(six(6) == -Q(337208, 3), "depth six")
            rank += 1
        require(rank == dims[w]-int(w >= 18), ("rank", w, columns))
        print(w, "columns", [(lo+2*(i//5), i%5+1) for i in columns],
              "+ ordinary" if w%2 else "", "+ (6,1)" if w == 18 else "",
              "rank", rank, "/", dims[w])

    for tail, indices, expected in (((3, 7), (8, 4, 3, 3), 360),
                                    ((3, 3, 5), (8, 4, 3, 2, 2), -240)):
        left, right = (3, 5)+tail, (5, 3)+tail
        word = encode(indices)
        value = binary(left, word)-binary(right, word)
        require(value == expected, ("missing direction", indices))
        print("Extra word", indices, "reads", value)
        # Compare the two implementations on the leading depth
        # by summing binary coefficients at a polynomial test point.
        d = len(indices)
        point = (0, 1, -2, 3, 5, 7)[:d+1]
        total = Q(0)
        for slots in combinations(range(1, sum(indices)), d-1):
            word = tuple(int(i == 0 or i in slots) for i in range(sum(indices)))
            gaps = "".join(map(str, word)).split("1")
            total += ((binary(left, word)-binary(right, word))*
                      prod(x**len(gap) for x, gap in zip(point, gaps)))
        require(total == evaluate(left, point)-evaluate(right, point),
                ("binary/polynomial", indices))
    print("PASS: exact ranks through weight 19 and both extra directions.")


if __name__ == "__main__":
    verify()
