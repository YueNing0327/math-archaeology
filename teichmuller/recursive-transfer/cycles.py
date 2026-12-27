"""Permutation test for the unavoidable longest internal cycle. Python 3.11+.
For n=5 this is also a sufficient geometric test for 1<p<=R5.
Input: nonnegative balanced rational edge flows, NOT the original weights.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations
from math import lcm
import argparse
import json
from pathlib import Path


def require(ok, why):
    if not ok:
        raise ValueError(why)


def parse(rows):
    require(isinstance(rows,list) and len(rows)>=4, 'need n>=4')
    n=len(rows)
    require(all(type(row) is list and len(row)==n for row in rows), 'not a square table')
    require(all(type(x) in (str,int) for row in rows for x in row),'use integers or fraction strings')
    q=[[Q(x) for x in row] for row in rows]
    for i in range(n):
        require(q[i][i]==0 and min(q[i])>=0, 'expect zero diagonal and nonnegative flow')
        require(sum(q[i])==sum(row[i] for row in q),f'flow imbalance at {i+1}')
    return q


def example(n, floor, mode):
    require(n>=4,'need at least four vertices')
    a=[[Q(floor) if i!=j else Q(0) for j in range(n)] for i in range(n)]
    def add(seq):
        for i,j in zip(seq,seq[1:]+seq[:1]):
            a[i][j]+=1
    if mode=='long':
        add(list(range(n)))
    else:
        add(list(range(n-1)))
        if mode=='two':
            add(list(range(n-2))+[n-1])
    return parse([list(map(str,row)) for row in a])


def linear_score(q,k,v):
    return (q[v[-1]][v[0]]-sum(q[i][j] for t,i in enumerate(v) for j in v[t+2:])
            -sum(q[k][j] for j in v[1:]))


def test_face(table,k,brute=False):
    n=len(table)
    require(0<=k<n,'bad face')
    scale=lcm(*(x.denominator for row in table for x in row))
    q=[[int(x*scale) for x in row] for row in table]
    free=tuple(i for i in range(n) if i!=k)
    value,order=0,None
    if brute:
        for v in permutations(free):
            val=linear_score(q,k,v)
            if val>value:
                value,order=val,v
    else:
        # If a prefix ending at i appends j, only edges to j from
        # earlier prefix vertices other than i count as forward skips.
        for start in free:
            @lru_cache(None)
            def best(mask,last):
                if mask==1<<start and last==start:
                    return 0,(start,)
                prev=mask^(1<<last)
                if prev==1<<start:
                    return q[k][last],(start,last)
                choices=[]
                for i in free:
                    if i==start or not prev>>i&1:
                        continue
                    base,prefix=best(prev,i)
                    extra=q[k][last]+sum(q[h][last] for h in prefix[:-1])
                    choices.append((base+extra,prefix+(last,)))
                return min(choices)
            mask=sum(1<<i for i in free)
            for last in free:
                if last==start:
                    continue
                cost,v=best(mask,last)
                val=q[last][start]-cost
                require(val==linear_score(q,k,v),'recurrence failed')
                if val>value:
                    value,order=val,v
            best.cache_clear()
    return Q(value,scale),order


def run(table):
    results=[test_face(table,k) for k in range(len(table))]
    positive=[(i,w) for i,(u,w) in enumerate(results) if u>0]
    require(len(positive)<=2,'too many exceptional normals')
    if len(positive)==2:
        (k,v),(l,w)=positive
        target=tuple(k if i==l else i for i in v)
        require(any(target==w[t:]+w[:t] for t in range(len(w))),'substitution rule')
    return results


def geometry_check(table,k,u):
    if len(table)!=5 or not all(table[i][j]>0 for i,j in permutations(range(5),2)):
        return 'graph only'
    if u == 0:
        return 'covered by cycle decomposition'
    if u <= 8*min(table[j][k] for j in range(5) if j!=k):
        return 'covered by extra endpoints'
    return 'unresolved'


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--table',type=Path,help='rational marginals as a square JSON array')
    p.add_argument('--demo',choices=['long','one','two'],default='two')
    p.add_argument('--vertices',type=int,default=5)
    p.add_argument('--floor',default='1/10')
    args=p.parse_args()
    table=(parse(json.loads(args.table.read_text('utf-8-sig'),parse_float=str)) if args.table else
           example(args.vertices,args.floor,args.demo))
    results=run(table)
    for i,(u,w) in enumerate(results,1):
        print('normal',i,':',u,('  '+' -> '.join(str(x+1) for x in w+w[:1]) if w else ''),geometry_check(table,i-1,u))
    if all(geometry_check(table,i,u).startswith('covered') for i,(u,w) in enumerate(results)):
        print('All five normals covered for 1 < p <= R5, assuming exact normalized marginals.')
    print('Positive = unavoidable in the cycle decomposition, not a geometric counterexample.')
