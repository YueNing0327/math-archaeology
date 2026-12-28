"""Slot counts and independent sparse probes. See ring-edge-cost.md."""
from math import gcd
from collections import Counter
from verify_ring_gap_marks import mobius
from verify_ring_edge_three import count
from verify_ring_edge_window import histogram as fast_histogram
from verify_ring_gap_edge49 import certify, generators, relation, require
from verify_ring_gap_trade_ray import predict


def histogram(n):
    letters = {0: ((4, 1),), 1: ((2, 1), (5, 1)),
               2: ((2, 1), (3, 1), (4, 1), (5, 2), (6, 2)),
               3: ((2, 1), (3, 1), (4, 1), (4, 1), (5, 2), (5, 2), (6, 2), (7, 2))}
    b = Counter()
    for j, family in letters.items():
        for s, t in family:
            for d in range(s, n+1):
                b[d, j, t] += 1
    rows = Counter({(0, 0, 0): 1})
    answer = Counter()
    history = {}
    for length in range(1, n//2+1):
        following = Counter()
        for (d, j, t), m in rows.items():
            for (a, f, r), v in b.items():
                if d+a <= n and j+f <= 3:
                    following[d+a, j+f, t+r] += v*m
        history[length] = following
        for d, j, t in following:
            prim = sum(mobius(e)*history[length//e][d//e, j//e, t//e]
                       for e in range(1, length+1) if gcd(length, d, j, t) % e == 0)
            if prim % length:
                raise ArithmeticError(("period", length))
            answer[d, j, t] += prim//length
        rows = following
    return answer

def main():
    hist = histogram(45)
    a = [1]
    for n in range(1, 46):
        a.append(a[-1]+(a[n-4] if n >= 4 else 0))
    for d in range(2, 46):
        for j in range(4):
            fast = fast_histogram(d, j)
            require(all(hist[d, j, t] == fast[t+1] for t in range(1, d+1)), ("slots", d, j))
        rows = [sum(hist[d, j, t] for t in range(1, d+1)) for j in range(4)]
        pairs = sum(a[i]*a[d-2-i] for i in range(d-1))
        if not d % 2:
            pairs -= a[(d-2)//2]
        expected = [predict(d), a[d-1],
                    a[d-1]+(a[d-4] if d >= 4 else 0)+pairs//2, count(d)]
        require(rows == expected, (d, rows, expected))
    print("PASS: 176 full slot histograms")
    for d, j in ((15, 2), (16, 1), (17, 0), (15, 3)):
        result = [hist[d, j, t] for t in range(1, (d+2*j)//4+1)]
        print("weight", 3*d+2*j, "depth", d, "increments from 2 sites", result,
              "total", sum(result))
    table = generators()
    markers = {"E": relation(table, [(3, 9, 1), (5, 7, -3)], 144),
               "F": relation(table, [(3, 13, 2), (5, 11, -7), (7, 9, 11)], 288)}
    for p, seed in ((1000033, 90733), (1000003, 12858)):
        certify(p, seed, markers, sparse=True)


if __name__ == "__main__":
    main()
