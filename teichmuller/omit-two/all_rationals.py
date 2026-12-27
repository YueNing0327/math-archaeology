"""Explicit strict integer examples with any positive rational minimum.

Python 3.11+, standard library. E.g. python -B all_rationals.py 5 13
--table prints just the 32 x 32 integer table for M=13/5 in that case.
--proof emits cyclic orders (numbered from 1) for both optima.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import pairwise
import json


def need(test, context):
    if not test:
        raise ArithmeticError(context)


def family(k, N=1, dense=True):
    if type(k) != int or type(N) != int or k < 2 or N < 1:
        raise ValueError("k >= 2 and N >= 1 must be integers")
    m = 6 * k
    n = m + 2
    H = tuple(range(m))
    Z = (m,m+1)
    F = lambda i: m+i%2
    segment = lambda start, steps: tuple((start+j) % m for j in range(steps+1))
    P = [(F(i),) + segment(i+4,m-4) for i in range(0,m,3)]
    D = [(F(i), F(i+1)) + segment(i+1,m-1) for i in range(0,m,3)]
    padding = []
    if dense:
        padding.extend(segment(i,d) for i in H for d in range(1,m-1))
        padding.extend((e,) + segment(i+1,m-1) for i in H for e in Z)
    prices = [[0]*n for i in range(n)]
    for i in H:
        for j in H:
            prices[i][j] = 1 if (j-i)%m == 1 else -((i-j)%m)
        for e in Z:
            prices[e][i] = prices[i][e] = 2-m//2-3*(e != F(i))
    prices[m][m+1] = prices[m+1][m] = -3

    def split(steps):
        parts = [(H,N-steps),(Z,N*(k-1)-steps*k)]
        parts.extend((c,N-steps) for c in P)
        parts.extend((c,steps) for c in D)
        parts.extend((c,N) for c in padding)
        return [(c,w) for c,w in parts if w]
    return prices,split(0),split(N*(k-1)//k),split(Q(N*(k-1),k))


def check(k, N, dense, price_check=False):
    y, base, integer, fractional = family(k,N,dense)
    n = len(y)
    m = n-2
    def recover(parts):
        q = [[0]*n for _ in range(n)]
        for c,w in parts:
            need(len(set(c)) == len(c) >= 2 and w > 0, "invalid cycle")
            for a,b in pairwise(c+c[:1]):
                q[a][b] += w
        return q
    table = recover(base)
    need(recover(integer)==recover(fractional)==table, "edge identity")
    need(all(type(w)==int for c,w in integer), "not integral")
    need(all((w*k).denominator == 1 for c,w in fractional), "denominator")
    need(not dense or all(table[i][j]>0 for i in range(n) for j in range(n)
                          if i != j), "not positive")
    score = sum(x*p for row,prices in zip(table,y) for x,p in zip(row,prices))
    need(score == 6*N, "dual value")
    M = sum(w for c,w in fractional if len(c)==m)
    I = sum(w for c,w in integer if len(c)==m)
    need(M==Q(N,k) and I==(N+k-1)//k, "cost mismatch")
    if price_check:
        from edge_pricing import maximum_mean
        val, c = maximum_mean(y, [[m]*n for i in range(n)])
        need(val == 0, ("dual constraint", val, c))
    return table, y, integer, fractional, M, I


def test():
    cases = 0
    for k in range(2,13):
        for dense in (False,True):
            for N in (1,k-1,k,k+1,5*k+3,10**24+7):
                check(k,N,dense,k<=4 and dense and N==k)
                cases += 1
    print(f"{cases} sparse/dense exact splits through k=12 (n=74); dual DP at k=2,3,4 OK.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs="?", default=5)
    parser.add_argument("N", type=int, nargs="?", default=1)
    flag = parser.add_mutually_exclusive_group()
    for mode in ("proof","table","test"):
        flag.add_argument("--"+mode,action="store_true")
    parser.add_argument("--sparse",action="store_true")
    parser.add_argument("--price-check",action="store_true")
    args = parser.parse_args()
    if args.test:
        test()
    else:
        table,y,integer,fractional,M,I = check(args.k,args.N,not args.sparse,args.price_check)
        data = {"n":len(y),"k":args.k,"N":args.N,"M":str(M),"I":I}
        if args.proof:
            def render(parts):
                return [{"cycle":[i+1 for i in c],"weight":str(w)} for c,w in parts]
            data.update(table=table,dual_numerators=y,dual_denominator=len(y)-2,
                        integer=render(integer),fractional=render(fractional))
        print(json.dumps(table if args.table else data))
