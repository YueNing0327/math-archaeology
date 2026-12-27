"""Exact finite allocation, with a witness for any unpayable collection.

Use allocate(needs, capacities, allowed). allowed[i] lists the indices of
resources which may serve request i. Amounts are integers or rational strings.
This solves the supplied finite model; it does not discretize a continuum.
"""
from collections import deque
from fractions import Fraction as F


def allocate(needs, capacities, allowed):
    d, c = list(map(F, needs)), list(map(F, capacities))
    n, m = len(d), len(c)
    accepts = [sorted(set(js)) for js in allowed]
    if len(accepts)!=n or any(j<0 or j>=m for js in accepts for j in js):
        raise ValueError("invalid allowed list")
    if any(x<0 for x in d+c):
        raise ValueError("negative demand or capacity")
    src, sink = n+m, n+m+1
    adj = [{} for _ in range(sink+1)]

    def add(a,b,v):
        adj[a][b],adj[b][a] = v,F(0)

    large = sum(d,F(1))
    for i,x in enumerate(d):
        add(src,i,x)
        for j in accepts[i]:
            add(i,n+j,large)
    for j,x in enumerate(c):
        add(n+j,sink,x)
    value=F(0)
    while True:
        pred = {src:src}
        queue = deque([src])
        while queue and sink not in pred:
            u=queue.popleft()
            for v,x in adj[u].items():
                if x>0 and v not in pred:
                    pred[v]=u
                    queue.append(v)
        if sink not in pred:
            break
        v=sink
        path=[]
        while v!=src:
            path.append((pred[v],v))
            v=pred[v]
        delta=min(adj[a][b] for a,b in path)
        for a,b in path:
            adj[a][b]-=delta
            adj[b][a]+=delta
        value+=delta

    deficit = sum(d)-value
    critical = [i for i in range(n) if i in pred]
    neighbors = [j for j in range(m) if n+j in pred]
    flows = {(i,j):adj[n+j][i] for i,row in enumerate(accepts)
             for j in row if adj[n+j][i]}
    if deficit!=sum(d[i] for i in critical)-sum(c[j] for j in neighbors):
        raise ArithmeticError("cut and allocation disagree")
    return deficit, critical, neighbors, flows
