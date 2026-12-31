"""Bounded nonnegative integer tables with given row and column sums."""
from collections import deque
from pathlib import Path
import json
import sys


def _vector(v):
    return isinstance(v, (list, tuple)) and v and all(type(t) is int and t >= 0 for t in v)


def _add(net, u, v, forward, backward=0):
    if forward or backward:
        net[u][v], net[v][u] = forward, backward


def _flow(net, source, sink, limit):
    """Send at most limit. If short, return source side of a deficient cut."""
    total = 0
    while total < limit:
        parent = {source: None}
        queue = deque([source])
        while queue and sink not in parent:
            u = queue.popleft()
            for v, cap in net[u].items():
                if cap and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if sink not in parent:
            return total, set(parent)
        d = limit - total
        v = sink
        while v != source:
            u = parent[v]
            d = min(d, net[u][v])
            v = u
        v = sink
        while v != source:
            u = parent[v]
            net[u][v] -= d
            net[v][u] += d
            v = u
        total += d
    return total, None


def _find(rows, cols, lo, hi):
    if not (_vector(rows) and _vector(cols)):
        raise ValueError('nonempty vectors of nonnegative integer sums required')
    m, n = len(rows), len(cols)
    for a in (lo, hi):
        if not (isinstance(a, (list, tuple)) and len(a)==m
                and all(_vector(row) and len(row)==n for row in a)):
            raise ValueError('bounds must be matching nonnegative integer matrices')
    for i in range(m):
        for j in range(n):
            if lo[i][j] > hi[i][j]:
                return None, dict(kind='bounds', cell=[i, j])
    if sum(rows) != sum(cols):
        return None, dict(kind='total', rows=sum(rows), cols=sum(cols))
    r = [a-sum(row) for a,row in zip(rows,lo)]
    c = [b-sum(col) for b,col in zip(cols,zip(*lo))]
    for name, vector in [('row',r), ('column',c)]:
        for idx,val in enumerate(vector):
            if val < 0:
                return None, dict(kind='lower', axis=name, index=idx, excess=-val)
    s, t = m+n, m+n+1
    net = [{} for _ in range(t+1)]
    for i, amount in enumerate(r):
        _add(net, s, i, amount)
        for j in range(n):
            _add(net, i, m+j, hi[i][j]-lo[i][j])
    for j, amount in enumerate(c):
        _add(net, m+j, t, amount)
    sent, cut = _flow(net, s, t, sum(r))
    if sent < sum(r):
        I = [i for i in range(m) if i in cut]
        J = [j for j in range(n) if m+j in cut]
        return None, dict(kind='cut', rows=I, cols=J, deficit=sum(r)-sent)
    return [[lo[i][j]+net[m+j].get(i,0) for j in range(n)] for i in range(m)], None


def feasible(rows, cols, lo, hi):
    """A feasible integer matrix or None. Malformed input raises ValueError."""
    return _find(rows, cols, lo, hi)[0]


def _change(net, m, i, j, sign):
    u, v = i, m+j
    if sign < 0:
        u, v = v, u
    cap = net[u].get(v,0)
    if not cap:
        return 0, []
    g = [row.copy() for row in net]
    del g[u][v], g[v][u]
    amount, _ = _flow(g, v, u, cap)
    if not amount:
        return 0, []
    entries = [[i,j,sign*amount]]
    for a in range(m):
        for b, residual in g[a].items():
            delta = net[a][b]-residual
            if delta:
                entries.append([a,b-m,delta])
    return sign*amount, entries


def solve(doc):
    if not isinstance(doc,dict) or set(doc) != {'rows','cols','lo','hi'}:
        raise ValueError('expected rows, cols, lo, hi')
    rows, cols, lo, hi = (doc[k] for k in ('rows','cols','lo','hi'))
    base, error = _find(rows, cols, lo, hi)
    if error:
        return dict(feasible=False, conflict=error)
    m, n = len(rows), len(cols)
    net = [{} for _ in range(m+n)]
    for i in range(m):
        for j in range(n):
            x = base[i][j]
            _add(net, i, m+j, hi[i][j]-x, x-lo[i][j])
    ranges, witnesses = [], []
    for i in range(m):
        line = []
        for j in range(n):
            x = base[i][j]
            a, left = _change(net, m, i, j, -1)
            b, right = _change(net, m, i, j, 1)
            line.append([x+a,x+b])
            if a or b:
                witnesses.append(dict(cell=[i,j], low_delta=left, high_delta=right))
        ranges.append(line)
    return dict(feasible=True, unique=not witnesses, base=base, ranges=ranges, witnesses=witnesses)


if __name__=='__main__':
    print(json.dumps(solve(json.loads(Path(sys.argv[1]).read_text(encoding='utf-8-sig'))),indent=2))
