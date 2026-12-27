"""Finite exact checks accompanying zero.md and bipartite.md. Python 3.11+."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations
from math import lcm
from pathlib import Path
from random import Random
import sys

import bipartite as bp

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "recursive-transfer"))
try:
    from flow5 import optimize
finally:
    sys.path.pop(0)


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def arcs(c):
    return tuple(zip(c, c[1:]+c[:1]))


def flow(*words):
    return Counter(edge for word in words for edge in arcs(tuple(map(int, word))))


def enumerate_cycles(n, support):
    return [p for length in range(2, n+1)
            for p in permutations(range(1,n+1), length)
            if min(p) == p[0] and all(e in support for e in arcs(p))]


def integer_solver(n, edges, cycles):
    index = {e:i for i,e in enumerate(edges)}
    containing = [[] for _ in edges]
    for c in cycles:
        ids = [index[e] for e in arcs(c)]
        for i in ids:
            containing[i].append((int(len(c) == n-2),ids))
    for options in containing:
        options.sort(key=lambda p:(p[0], -len(p[1])))

    @lru_cache(maxsize=180000)
    def price(state):
        if not any(state):
            return 0
        pivot = min((i for i,v in enumerate(state) if v), key=lambda i:len(containing[i]))
        best = sum(state)+1
        for cost,ids in containing[pivot]:
            if cost < best and all(state[i] for i in ids):
                rest = list(state)
                for i in ids:
                    rest[i] -= 1
                best = min(best, cost + price(tuple(rest)))
                if best == 0:
                    break
        check(best <= sum(state), "unbalanced state")
        return best
    return price


def identities():
    d = ("16","25","36","45")
    q = flow("1234",*d,"56")
    check(len(q) == 14 and set(q.values()) == {1}, "binary support")
    check(q+q+q == flow("123456","123654","125634","165234",*d,*d,"56"), "3Q")
    check(q+q == flow("1236","125634","165234",*d,"45","56"), "2Q")
    r = q-flow("16")
    check(r+r == flow("2345","125634","123654","56","36","25","45"), "2Q'")
    check(bp.example() == matrix(q), "default input")
    check(bp.solve(matrix(r))["M"] == F(1,2), "price 1/2")

    t = flow("123","12","13425","13524")
    free = ("12","13","24","25","1234","1235","13425","13524")
    check(t+t == flow(*free,"12","13"), "2T")
    check(t+flow("1342") == flow("1352","12","13425","24","1234","13"), "mod two")
    for n,g in [(5,t),(6,q)]:
        cycles = enumerate_cycles(n,g)
        price = integer_solver(n,list(g),cycles)
        if n == 5:
            check({c for c in cycles if len(c)!=3} ==
                  {tuple(map(int,c)) for c in (*free,"1342","1352")}, "ten free cycles")
        for k in range(1,7):
            expected = k%2 if n == 5 else int(k%3 != 0)
            check(price(tuple(k*v for v in g.values())) == expected, "multiple")
    print("Five- and six-point identities and integer multiples 1..6 OK.")


def matrix(q):
    return [[q[i,j] for j in range(1,7)] for i in range(1,7)]


EDGES = tuple((i,j) for i,j in permutations(range(1,7),2) if (i+j)%2)
CYCLES = enumerate_cycles(6,EDGES)
LP = [[int(e in arcs(c)) for c in CYCLES] for e in EDGES]
COST = [int(len(c)==4) for c in CYCLES]


def linear_price(q):
    scale = lcm(*(v.denominator for v in q.values()))
    rhs = [int(q[e]*scale) for e in EDGES]
    x,y,_ = optimize(LP,rhs,COST)
    check(all(v >= 0 for v in x.values()), "negative solution")
    check(all(sum(row[j]*v for j,v in x.items()) == a
              for row,a in zip(LP,rhs)), "LP primal recovery")
    check(all(sum(y[i]*row[j] for i,row in enumerate(LP)) <= w
              for j,w in enumerate(COST)), "LP dual feasibility")
    value = sum((v*COST[j] for j,v in x.items()), F(0))
    check(value == sum(b*z for b,z in zip(rhs,y)), "LP duality")
    return value/scale


def verify_witness(q, integer):
    obj = bp.solve(matrix(q),integer)
    used = Counter()
    price = F(0)
    for item in obj["cycles"]:
        c,x = item["cycle"], item["weight"]
        check(x > 0 and (not integer or x.denominator == 1), "invalid weight")
        if not integer and all(v.denominator == 1 for v in q.values()):
            denom = 2 if obj["M"] else 3
            check(denom%x.denominator == 0, "unexpected denominator")
        check(c in CYCLES, "invalid simple cycle")
        for e in arcs(c):
            used[e] += x
        if len(c)==4:
            price += x
    check(q == used and price == obj["value"], "decomposition certificate")
    return price


def all_binary(price):
    # Generate all binary tables independently: two 9-bit layers must have
    # equal endpoint counts. The nominal matching indices are never used.
    groups = {}
    forward = [(i,j) for i,j in EDGES if i%2]
    for mask in range(1<<9):
        part = [e for k,e in enumerate(forward) if (mask>>k)&1]
        degrees = Counter(a for e in part for a in e)
        groups.setdefault(tuple(degrees[i] for i in range(1,7)),[]).append(part)
    count = Counter()
    for pool in groups.values():
        for a in pool:
            for b in pool:
                q = Counter(a+[(v,u) for u,v in b])
                M = verify_witness(q,False)
                I = verify_witness(q,True)
                check(price(tuple(q[e] for e in EDGES)) == I, "binary integer optimum")
                # Independent LP on nonintegral gaps and every strictly positive M.
                if M or I:
                    check(linear_price(q)==M, "binary fractional optimum")
                count[M,I]+=1
    print("All balanced binary K3,3 tables:",sum(count.values()),
          "holes:",count[0,1],"half-price:",count[F(1,2),1])


def random_tests(price):
    rng = Random(709164)
    for k in range(180):
        q = Counter()
        for _ in range(rng.randrange(1,7)):
            a = 1 if k < 90 else F(rng.randrange(1,11),rng.randrange(1,10))
            for e in arcs(rng.choice(CYCLES)):
                q[e] += a
        M=verify_witness(q,False)
        check(linear_price(q)==M, "seeded fractional optimum")
        if k<90:
            I=verify_witness(q,True)
            check(price(tuple(q[e] for e in EDGES))==I, "seeded integer optimum")
    print("180 additional rational LP checks and 90 integer minimizations OK.")


if __name__ == "__main__":
    identities()
    check(len(CYCLES)==39, "full bipartite cycle count")
    price = integer_solver(6,EDGES,CYCLES)
    all_binary(price)
    random_tests(price)
