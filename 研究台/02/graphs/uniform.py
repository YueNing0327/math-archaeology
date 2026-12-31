"""Construct an ambiguity on a prescribed cycle, and solve fixed-price recovery
for nonconstant uniform row and column sums. Python 3.10+, exact integers.
"""
from __future__ import annotations
import argparse, math, json
from pathlib import Path

def need(b,msg):
    if not b:raise ValueError(msg)

def regular(m,n,r):
    need(all(type(x) is int for x in (m,n,r)) and m>=2 and n>=2 and 0<r<n and r*m%n==0,'incompatible or constant margins')
    g=math.gcd(r,n)
    return r*m//n,r//g,n//g

def two_tables(m,n,r,rows,cols):
    """Rows and cols list the alternating cycle in order; the differing cells
    are (rows[i],cols[i]) and (rows[i],cols[(i+1)%k]).
    """
    c,a,d=regular(m,n,r)
    need(m*n<=20000,'example construction limit')
    k=len(rows)
    need(k==len(cols) and 2<=k<=min(m,n),'bad cycle size')
    def rearrange(v,t):
        need(all(type(x) is int and 0<=x<t for x in v) and len(set(v))==k,'cycle must be simple')
        return list(v)+sorted(set(range(t))-set(v))
    rho=rearrange(rows,m);sig=rearrange(cols,n)
    ring={(i,x) for i in range(k) for x in (i,(i+1)%k)}
    count=0
    if k<d:
        # Distinct residues at the two endpoints of every changing arc.
        b=min(a,d-a)
        shifts={0,*[x for x in range(1,d) if x not in (1,d-k+1)][:b-1]}
        need(len(shifts)==b,'too few shifts')
        X=[[int(((j-i)%d in shifts)==(b==a)) for j in range(n)] for i in range(m)]
        Y=[row[:] for row in X]
        for i,j in ring:Y[i][j]^=1
        if b!=a:X,Y=Y,X
        method='residue_blocks'
    else:
        # Work in units of 1/u. The cycle is kept integral throughout.
        u=d*max(1,k-2)
        X=[[a*(u//d) if max(i,j)>=k else (u*int(i==j) if (i,j) in ring else k*a-d)
            for j in range(n)] for i in range(m)]
        graph=[set() for _ in range(m+n)]
        for i,row in enumerate(X):
            for j,v in enumerate(row):
                if 0<v<u:
                    graph[i].add(j+m);graph[j+m].add(i)
        while (start:=next((i for i,v in enumerate(graph) if v),None)) is not None:
            path=[start];idx={start:0}
            while True:
                p=path[-1]
                need(len(graph[p])>=2,'fractional leaf')
                q=min(v for v in graph[p] if len(path)==1 or v!=path[-2])
                if q in idx:break
                idx[q]=len(path);path.append(q)
            cycle=path[idx[q]:]
            edges=[(min(i,j),max(i,j)-m) for i,j in zip(cycle,cycle[1:]+[cycle[0]])]
            delta=min(X[i][j] if t%2 else u-X[i][j] for t,(i,j) in enumerate(edges))
            for t,(i,j) in enumerate(edges):
                X[i][j]+=(-1 if t%2 else 1)*delta
                if X[i][j] in (0,u):
                    graph[i].remove(j+m);graph[j+m].remove(i)
            count+=1
        need(all(z in (0,u) for row in X for z in row),'inexact integral completion')
        X=[[z//u for z in row] for row in X]
        Y=[row[:] for row in X]
        for i,j in ring:Y[i][j]^=1
        method='integer_rounding'
    def write(t):
        need(all(sum(row)==r for row in t) and all(sum(col)==c for col in zip(*t)),'bad margins')
        ans=[['']*n for _ in range(m)]
        for i,row in enumerate(t):
            for j,z in enumerate(row):ans[rho[i]][sig[j]]=str(z)
        return [''.join(row) for row in ans]
    need(all(X[i][i]==1 and X[i][(i+1)%k]==0 for i in range(k)),'orientation')
    return dict(left=write(X),right=write(Y),method=method,roundings=count)

def fixed(cost):
    """Maximum spanning tree = cells left unread. Use on any active uniform margins."""
    m,n=len(cost),len(cost[0])
    need(m and n and all(len(r)==n and all(type(x) is int and x>=0 for x in r) for r in cost),'cost matrix')
    parent=list(range(m+n))
    def find(v):
        while v!=parent[v]:
            parent[v]=parent[parent[v]];v=parent[v]
        return v
    pay=0;read=[];tree=[]
    for charge,i,j in sorted((-v,i,j) for i,row in enumerate(cost) for j,v in enumerate(row)):
        a=find(i);b=find(j+m)
        if a==b:
            pay-=charge;read.append((i,j))
        else:
            parent[a]=b;tree.append((i,j))
    need(len(tree)==m+n-1,'tree size')
    return dict(cost=pay,read=sorted(read),tree=sorted(tree))

def decode(m,n,r,answers):
    """Recover exact table from a fixed plan and correct readings; reject inconsistency."""
    c,_,_=regular(m,n,r)
    a=[[None]*n for _ in range(m)]
    s=[r]*m+[c]*n
    h=[set(range(m,m+n)) for _ in range(m)]+[set(range(m)) for _ in range(n)]
    def put(i,j,z):
        need(all(type(x) is int for x in (i,j,z)) and 0<=i<m and 0<=j<n and z in (0,1) and a[i][j] is None,'invalid bit or repeat')
        a[i][j]=z;h[i].remove(j+m);h[j+m].remove(i);s[i]-=z;s[j+m]-=z
    for row in answers:put(*row)
    q=[i for i,B in enumerate(h) if len(B)==1]
    while q:
        p=q.pop()
        if not h[p]:continue
        v=next(iter(h[p]))
        put(min(p,v),max(p,v)-m,s[p])
        if len(h[v])==1:q.append(v)
    need(not any(h) and not any(s),'unread graph must be acyclic and margins consistent')
    return [''.join(map(str,row)) for row in a]

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('m',type=int);p.add_argument('n',type=int);p.add_argument('r',type=int)
    p.add_argument('k',type=int,nargs='?',help='optional half-length of a prescribed ring example')
    p.add_argument('--cost',type=Path,help='JSON file containing just a cost matrix')
    p.add_argument('--answers',type=Path,help='JSON list [row,column,bit] triples, zero-based indices')
    d=p.parse_args()
    try:
        c,_,_=regular(d.m,d.n,d.r)
        need(d.m*d.n<=20000,'explicit matrix too large')
        mat=json.loads(d.cost.read_bytes()) if d.cost else [[1]*d.n for _ in range(d.m)]
        need(len(mat)==d.m and len(mat[0])==d.n,'cost shape')
        result=dict(column_sum=c,fixed=fixed(mat))
        if d.k is not None:result.update(witness=two_tables(d.m,d.n,d.r,range(d.k),range(d.k)))
        if d.answers:result.update(table=decode(d.m,d.n,d.r,json.loads(d.answers.read_bytes())))
        print(json.dumps(result,indent=2))
    except (ValueError,TypeError,OSError) as e:p.error(str(e))
