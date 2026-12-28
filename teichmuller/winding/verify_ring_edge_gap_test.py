"""Second trade and an obstruction. See ring-edge-gap-test.md."""
from collections import Counter, defaultdict
from math import comb
from verify_ring_gap_trade import read, require, symbol
from verify_ring_gap_five import compositions


def gap_table():
    groups = [defaultdict(Counter), defaultdict(Counter)]
    for gaps in compositions(5, 4):
        i, j, k, _ = gaps
        sites = (0, i+1, i+j+2, i+j+k+3)
        for data, poly in zip(groups, read(sites)):
            for powers, c in poly.items():
                data[powers][gaps] = c
    symbol.cache_clear()
    for name, data in zip(("P", "Q"), groups):
        stats = Counter()
        for powers, table in data.items():
            derivative = Counter()
            peaks = [0]*4
            for g, c in table.items():
                for i, e in enumerate(g):
                    peaks[i] = max(peaks[i], e)
                    if e:
                        derivative[g[:i]+(e-1,)+g[i+1:]] += e*c
            require(not any(derivative.values()), ("gap translation", name, powers))
            h = min(sum(v != 0 for v in k) for k in table)
            require(sum(peaks) >= 10 and len(table) >= (7-h)*2**(h-1), ("cost", powers))
            stats[h] += 1
        print("PASS", name, len(data), "gap tables, by order:", dict(sorted(stats.items())))


def comm(f, g):
    out = Counter()
    for w, c in f.items():
        for v, a in g.items():
            out[w+v] += c*a
            out[v+w] -= c*a
    return {w: c for w, c in out.items() if c}


def ad(f, g, n):
    for _ in range(n):
        g = comm(f, g)
    return g


def cyclic_derivative(q):
    def U(i):
        return ad({"0": 1}, {"1": 1}, i)
    tail = ad(U(1), U(2*q-4), 2*q-2)
    out = Counter()
    for a, c in U(2).items():
        for b, v in tail.items():
            w = a+b
            for i, x in enumerate(w):
                if x == "1":
                    out[w[i+1:]+w[:i]] += c*v
    return {tuple(map(len, w.split("1"))): c for w, c in out.items() if c}


def polynomial(q, points):
    n = 2*q
    diff = [points[i]-points[(i+1) % n] for i in range(n)]
    value = 0
    for i in range(n):
        for j in range(n-1):
            value += ((-1)**j*comb(n-2, j)*diff[i]*diff[(i+j+1) % n]**(n-5))
    for x in diff:
        value *= x
    return value


def witness(q):
    alternating = [0, 1]*q
    expected = (-1)**(q+1)*2*q*2**(2*q-2)
    require(polynomial(q, alternating) == expected, ("alternating", q))
    tail = alternating[2:]
    inserted = sum(polynomial(q, [0]+tail[:j]+[1]+tail[j:]) for j in range(len(tail)+1))
    require(inserted == expected, ("insertion", q))
    if q <= 4:
        table = cyclic_derivative(q)
        require(min(sum(j > 0 for j in w) for w in table) == q, ("sites", q))
        require(all(len(w) == 2*q and sum(w) == 4*q-4 for w in table), "grading")
        for inputs in (alternating, list(range(2*q)), [i*i % 11 for i in range(2*q)]):
            value = 0
            for w, c in table.items():
                for v, e in zip(inputs, w):
                    c *= v**e
                value += c
            require(value == polynomial(q, inputs), ("trace", q, inputs))


if __name__ == "__main__":
    gap_table()
    for q in range(3, 17):
        witness(q)
    print("PASS: cyclic derivative at 3,4 and insertion obstruction through 16")
