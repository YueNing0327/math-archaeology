"""Exact six-point bipartite cycle decomposition from bipartite.md.

Python 3.11+, no dependencies. Input: 6x6 balanced adjacency matrix with edges
between {1,3,5} and {2,4,6}. Use exact integers or quoted rational strings.
Default: the binary example Q in zero.md. The --integer flag also requires
integer input and returns an optimal integer decomposition.
"""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path

THREE = range(3)
CELLS = tuple(product(THREE, repeat=2))
EVEN = ((0, 1, 2), (1, 2, 0), (2, 0, 1))
ODD = ((0, 2, 1), (2, 1, 0), (1, 0, 2))
EDGE = {}
for i, j in CELLS:
    r, = (r for r in THREE if EVEN[i][r] == ODD[j][r])
    EDGE[i, j] = (2*r+1, 2*EVEN[i][r]+2)


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def parse(rows, integer=False):
    check(isinstance(rows, list) and len(rows) == 6 and all(
        isinstance(row, list) and len(row) == 6 for row in rows), "expected 6x6 matrix")
    check(all(type(x) in (int, str, F) for row in rows for x in row),
          "use integers or quoted fractions")
    q = [list(map(F, row)) for row in rows]
    for a, row in enumerate(q):
        check(all(v >= 0 and (not v or (a+b) % 2) for b, v in enumerate(row)),
              "nonnegative entries between odd and even vertices only")
        check(not integer or all(v.denominator == 1 for v in row), "integer input required")
        check(sum(row) == sum(r[a] for r in q), "unbalanced flow")
    return q


def example():
    q = [[0]*6 for _ in range(6)]
    for word in ["1234", "16", "25", "36", "45", "56"]:
        for a, b in zip(word, word[1:] + word[:1]):
            q[int(a)-1][int(b)-1] += 1
    return q


def potentials(q):
    a = {e:q[u-1][v-1] for e, (u, v) in EDGE.items()}
    z = {e:a[e]-q[v-1][u-1] for e, (u, v) in EDGE.items()}
    p = [sum(z[i,j] for j in THREE)/3 for i in THREE]
    r = [-sum(z[i,j] for i in THREE)/3 for j in THREE]
    check(all(p[i]-r[j] == z[i,j] for i,j in CELLS), "potential reconstruction")
    d = {(i,j):p[i]-a[i,j] for i,j in CELLS}
    g = {(i,j):-r[j]-a[i,j] for i,j in CELLS}
    return p, r, d, g


def positive(t):
    return max(F(0), t)


def minimum(p, d, g, integer):
    d1, d2 = sorted(d.values(), reverse=True)[:2]
    g1, g2 = sorted(g.values(), reverse=True)[:2]
    M = max(F(0), 3*d1/2, 3*g1/2, 2*d1+d2, 2*g1+g2, d1+g1, d1+d2+g1+g2)
    # Negative-slope constraints give the left endpoint of the optimal interval.
    t = max(-M/3, 2*d1-M, 2*(g1+g2)-M)
    def value(t):
        return max(2*sum(positive(x+t) for x in d.values())-3*t,
                   2*sum(positive(x-t) for x in g.values())+3*t)
    check(value(t) == M, "closed formula vs convex minimum")
    if integer:
        h = (t+p[0])//1-p[0]
        t = min((h, h+1), key=value)
        expected = F(int(p[0].denominator != 1)) if not M else F(-(-M//1))
        check(value(t) == expected, "integer law")
    return M, t, value(t)


def match(left, right, total):
    for i,j in CELLS:
        amount = min(left[i], right[j], total)
        if amount:
            left[i] -= amount
            right[j] -= amount
            total -= amount
            yield i,j,amount
    check(total == 0, "unmatched demand")


def solve(rows, integer=False):
    q = parse(rows, integer)
    p, r, d, g = potentials(q)
    M,t,value = minimum(p, d, g, integer)
    residual = [row.copy() for row in q]
    cycles = defaultdict(F)

    def record(vertices, amount):
        vertices = tuple(vertices)
        check(len(set(vertices)) == len(vertices) and len(vertices) in (2,4,6),
              "simple cycles required")
        check(amount > 0 and (not integer or amount.denominator == 1), "invalid weight")
        for u,v in zip(vertices, vertices[1:]+vertices[:1]):
            residual[u-1][v-1] -= amount
            check(residual[u-1][v-1] >= 0, "arc overdraw")
        first = vertices.index(min(vertices))
        cycles[vertices[first:] + vertices[:first]] += amount

    def combine(forward, backward, amount):
        # Common matching edges were not spent: trace only the nontrivial cycle.
        successor = {}
        for i in THREE:
            if forward[i] != backward[i]:
                successor[2*i+1] = 2*forward[i]+2
                successor[2*backward[i]+2] = 2*i+1
        first = min(successor)
        vertices = [first]
        while True:
            u = successor.pop(vertices[-1])
            if u == first:
                break
            vertices.append(u)
        check(not successor, "unexpected cycle components")
        record(vertices, amount)

    P = [x+t for x in p]
    R = [x+t for x in r]
    left, right = {}, {}
    for sign, deficit in [(1,d), (-1,g)]:
        l = left[sign] = [positive(sign*x) for x in P]
        h = right[sign] = [positive(sign*x) for x in R]
        target = (value+sign*3*t)/2
        def rectangle(i,j,weight):
            if sign == 1:
                combine(EVEN[i], ODD[j], weight)
            else:
                combine(ODD[j], EVEN[i], weight)
        for i,j in CELLS:
            x = positive(deficit[i,j]+sign*t)
            if x:
                rectangle(i,j,x)
                l[i] -= x
                h[j] -= x
                target -= x
        check(min(l+h+[target]) >= 0, "capacity bound")
        for i,j,x in match(l,h,target):
            rectangle(i,j,x)
    for i,j,x in match(left[1], left[-1], sum(left[1])):
        combine(EVEN[i], EVEN[j], x)
    for i,j,x in match(right[-1], right[1], sum(right[-1])):
        combine(ODD[i], ODD[j], x)
    for u,v in EDGE.values():
        x = residual[u-1][v-1]
        if x:
            record([u,v], x)
    check(not any(any(row) for row in residual), "nonzero residual")
    check(sum(x for c,x in cycles.items() if len(c) == 4) == value, "wrong price")
    return {"table":q, "integer":integer, "M":M, "value":value, "t":t, "p":p, "r":r,
            "cycles":[{"cycle":c, "weight":x} for c,x in sorted(cycles.items())]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path)
    parser.add_argument("--integer", action="store_true")
    args = parser.parse_args()
    try:
        rows = json.loads(args.table.read_text("utf-8-sig")) if args.table else example()
        print(json.dumps(solve(rows, args.integer), default=str, indent=2))
    except (OSError, TypeError, ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))
