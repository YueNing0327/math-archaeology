"""All finite line counts together: count the universal invisible directions."""
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import comb

from verify_ring_slope_upper import dimensions, require


@lru_cache(None)
def restricted(w, k):
    if w == 0:
        return 1
    if w < 0 or k == 0:
        return 0
    if w < k:
        return restricted(w, w)
    return restricted(w, k-1)+restricted(w-k, k)


def count():
    # Independent Euler-product computation of the exponents and partitions.
    limit = 255
    v = dimensions(limit)
    series = [1, 0, 1]
    while len(series) <= limit:
        series.append(series[-2]+series[-3])
    p = [1]+[0]*limit
    for w in range(1, limit+1):
        require(series[w] == v[w], ("factor", w))
        for i in range(w, limit+1):
            p[i] += p[i-w]
        for i in range(limit, w-1, -1):
            series[i] += sum((-1)**k*comb(v[w], k)*series[i-k*w]
                             for k in range(1, 1+i//w))
    require(not any(series[1:]), "product")
    require(all(p[w] == restricted(w, w) for w in range(limit+1)), "partitions")
    deficits = {}
    for w in range(3, limit+1):
        upper = sum(p[:w:2])-p[w]
        if w % 2 == 0:
            upper += p[w+1]-p[w]
        raw = 0
        for d in range(1, w+1):
            n = w-d
            size = sum(restricted(n-k, d-1) for k in range((w+1) % 2, n+1, 2))
            rank = restricted(n, d)
            if w % 2 == 0:
                rank -= restricted(n, d+1)-restricted(n-1, d+1)
            require(0 <= rank <= size, ("projection", w, d))
            raw += size-rank
        require(upper == raw, ("telescoping", w, raw))
        deficits[w] = v[w]-(w % 2)-upper
        if w in (75, 76, 77, 78, 100):
            print("W, primitive, image cap, kernel bound:", w, v[w], upper, deficits[w])
    require(deficits[76] == 4506586 and deficits[100] == 15791061765, "table")
    require([w for w in deficits if deficits[w] > 0] == list(range(76, 256)), "range")
    print("PASS: weight 76 through 255; the remaining weights use analytic bounds.")


def projection(w, d):
    # Work in y_0=0. Symmetrize the last d entries after applying
    # the endpoint sign projection to a middle-orbit monomial.
    prime = 1000003
    n = w-d
    pivots = {}

    def multisets(total, length, low=0):
        if not length:
            if total == 0:
                yield ()
            return
        for i in range(low, total//length+1):
            for tail in multisets(total-i, length-1, i):
                yield (i,)+tail

    for last in range(n+1):
        for mid in multisets(n-last, d-1):
            row = defaultdict(int)
            row[tuple(sorted(mid+(last,)))] = 1
            # After swapping endpoints use y_i-y_d and -y_d.
            for k in product(*(range(i+1) for i in mid)):
                col = tuple(sorted(k+(n-sum(k),)))
                coeff = (-1)**(w+1+n-sum(k))
                for a, b in zip(mid, k):
                    coeff *= comb(a, b)
                row[col] += coeff
            row = {i: t % prime for i, t in row.items() if t % prime}
            while row:
                k = min(row)
                if k not in pivots:
                    inv = pow(row[k], -1, prime)
                    pivots[k] = {i: t*inv % prime for i, t in row.items()}
                    break
                a = row[k]
                for i, t in pivots[k].items():
                    u = (row.get(i, 0)-a*t) % prime
                    if u:
                        row[i] = u
                    else:
                        row.pop(i, None)
    expected = restricted(n, d)
    if w % 2 == 0:
        expected -= restricted(n, d+1)-restricted(n-1, d+1)
    require(len(pivots) == expected, ("direct symmetrization", w, d))


if __name__ == "__main__":
    count()
    for weight in range(3, 17):
        for depth in range(1, weight+1):
            projection(weight, depth)
    print("PASS: direct projection matrices for every depth through weight 16.")
