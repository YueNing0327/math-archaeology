"""Compact full-support family (all-rationals.md, section 4).

Run with no arguments for cross-checks or pass m k N to output the
(m+2)-by-(m+2) integral table of fractional minimum N/k as JSON.
"""
import sys
import json
from itertools import pairwise
from edge_pricing import maximum_mean


def require(test, reason):
    if not test:
        raise ArithmeticError(reason)


def build(m, k, N=1):
    require(m >= 2*k >= 4 and N >= 1, "expected m >= 2k >= 4 and positive N")
    n, A, B = m+2, m, m+1
    y,q,fees = ([[0]*n for _ in range(n)] for _ in range(3))
    y[B][A] = -1
    fees[A][B] = fees[B][A] = k
    for j in range(k):
        fees[B][2*j+1] = fees[2*j+1][B] = 1
    for i in range(m):
        for j in range(m):
            y[i][j] = (k if i == m-1 and j == 0 else -k if j > i+1 else 0)
        for E in (A,B):
            u = k if i>=2*k else i//2 + int(E == B or i%2 == 0)
            y[i][E] = u
            y[E][(i+1)%m] = k*(i==m-1)-k-u

    def add(c, w=1, price=0):
        require(len(c) == len(set(c)) >= 2 and (len(c) != m or price==k), "cycle")
        require(sum(y[i][j] for i,j in pairwise(c+c[:1])) == price, "edge price")
        for i,j in pairwise(c+c[:1]):
            q[i][j] += N*w

    def path(i,h):
        return [(i+t)%m for t in range(h+1)]
    add(list(range(m)),price=k)
    add([A,B],k-1,-1)
    for j in range(k):
        start,end = 2*((j-1)%k), (2*j+2)%m
        add([A]+path(end,(start-end)%m))
        add([B]+path(2*j+1,m-1))
    for i in range(m):
        for d in range(1,m-1):
            add(path(i,d))
        for E in (A,B):
            add([E]+path(i,m-1))
    require(all(q[i][j]>0 for i in range(n) for j in range(n) if i!=j),"support")
    require(sum(q[i][j]*y[i][j] for i in range(n) for j in range(n)) == N, "dual")
    return q, y, fees


def main():
    count = 0
    for m in range(4,16):
        for k in range(2,m//2+1):
            q,y,c = build(m,k,k+2)
            val, cyc = maximum_mean(y,c)
            require(val==0,(m,k,val,cyc))
            count += 1
    print(f"{count} compact positive integer tables, all m=4..15 and 2<=k<=m/2: exact dual and padding OK.")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        main()
    elif len(sys.argv) == 4:
        print(json.dumps(build(*map(int,sys.argv[1:]))[0]))
    else:
        raise SystemExit("usage: python -B verify_extension.py [m k N]")
