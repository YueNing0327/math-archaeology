"""Exact rational optimizer and primal/dual checker for paths.md (4).

Python 3.11+, no packages. The table is the stationary marginal q, NOT the
coefficient matrix in the original norm. Vertices 1..5; --face is the normal.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import permutations, product
from math import lcm, gcd
from pathlib import Path
import json


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def parse_table(rows):
    check(type(rows) is list and len(rows) == 5 and
          all(type(row) is list and len(row) == 5 for row in rows), 'expected 5 x 5')
    check(all(type(x) in (str, int) for row in rows for x in row),
          'use integers or strings for exact decimals/fractions')
    table = [[Q(x) for x in row] for row in rows]
    for i in range(5):
        check(all((v == 0 if i == j else v > 0) for j, v in enumerate(table[i])),
              'diagonal must vanish; all other entries must be positive')
        check(sum(table[i]) == sum(row[i] for row in table), f'unbalanced at {i+1}')
    return table


def example(e='1/10', size=4):
    q = [[Q(0) if i == j else Q(e) for j in range(5)] for i in range(5)]
    for i in range(size):
        q[i][(i+1) % size] += 1
    return parse_table([list(map(str, row)) for row in q])


def columns(k, full):
    if full=='all':
        # Every rooted simple cycle is paid by the new three-step P proof.
        # Non-simple paths split into these and cycles of <=3 free edges.
        for size in range(2,6):
            for nodes in permutations(range(5),size):
                if min(nodes)!=nodes[0]:
                    continue
                route=nodes+nodes[:1]
                tags=''.join('N' if k in (i,j) else 'P' for i,j in zip(route,route[1:]))
                yield route,tags,int(k not in nodes and size==4)
        return
    free = [i for i in range(5) if i != k]
    words = ['', 'C', 'P', 'CC', 'CP', 'CCC', 'CCP', 'CPC', 'CPP']
    if full:
        words += ['PC', 'PP']
    for word in words:
        for nodes in product(free, repeat=len(word)+1):
            if all(i != j for i, j in zip(nodes, nodes[1:])):
                yield ((k, *nodes, k), 'N'+word+'N', 0)
    for n in [2, 3, 4]:
        for nodes in permutations(free, n):
            if nodes[0] != min(nodes):
                continue
            yield ((*nodes,nodes[0]), 'P'*n, int(n == 4))
            if n == 2:
                yield ((*nodes,nodes[0]), 'CC', 0)


def key(col):
    nodes, word, _ = col
    return ''.join(str(i+1) for i in nodes) + ':' + word


def system(q, k, full):
    check(k in range(5), 'face must be 1..5')
    edges = list(permutations(range(5), 2))
    choices = list(columns(k, full))
    A = [[0]*len(choices) for _ in edges]
    C = {ij:[0]*len(choices) for ij in edges}
    index = {ij:r for r,ij in enumerate(edges)}
    for t,(nodes,tags,_) in enumerate(choices):
        for ij, tag in zip(zip(nodes, nodes[1:]), tags):
            A[index[ij]][t] += 1
            C[ij][t] += int(tag == 'C')
    # Scale all flow amounts to integers; the final optimum is divided by scale.
    scale = lcm(*(x.denominator for row in q for x in row))
    b = [int(scale*q[i][j]) for i,j in edges]
    if full=='all':
        return choices, A, b, scale
    for i in range(5):
        if i == k:
            continue
        j0,j1,j2 = [j for j in range(5) if j not in (k,i)]
        u = int(scale*q[i][j0])
        for j in (j1,j2):
            v = int(scale*q[i][j])
            common = gcd(u,v)
            A.append([(u*x-v*y)//common for x,y in zip(C[i,j],C[i,j0])])
            b.append(0)
    return choices, A, b, scale


def optimize(A,b,c):
    """Fraction-free simplex; lexicographic phase-I, phase-II cost. Bland fallback on repeated basis."""
    m,n = len(A),len(c)
    basis = list(range(n,n+m))
    T = [row+[int(i == j) for j in range(m)]+[b[i]] for i,row in enumerate(A)]
    # Reduced costs (last field is minus the objective).
    T += [[-sum(row[j] for row in T) if j < n or j == n+m else 0
           for j in range(n+m+1)], list(c)+[0]*(m+1)]
    d, pivots = 1, 0
    seen, bland = set(), False
    while True:
        state = tuple(basis)
        if state in seen:
            bland = True
        seen.add(state)
        if bland:
            e = next((j for j in range(n+m) if (T[m][j],T[m+1][j]) < (0,0)), None)
        else:
            e = min(range(n+m),key=lambda j:(T[m][j],T[m+1][j]))
            if (T[m][e],T[m+1][e]) >= (0,0):
                e = None
        if e is None:
            break
        candidates = [i for i in range(m) if T[i][e] > 0]
        check(candidates, 'unbounded objective')
        r = min(candidates, key=lambda i:(Q(T[i][-1],T[i][e]),basis[i]))
        pivot, row = T[r][e], T[r]
        for i,R in enumerate(T):
            if i == r:
                continue
            f = R[e]
            if f == 0 and pivot == d:
                continue
            T[i] = [(pivot*x-f*y)//d for x,y in zip(R,row)]
        basis[r], d = e, pivot
        pivots += 1
    check(T[m][-1] == 0, 'infeasible path library')
    x = {j:Q(T[i][-1],d) for i,j in enumerate(basis) if j<n and T[i][-1]}
    # Convert the lexicographic dual into a single exact feasible dual.
    big = max([0] + [(-T[m+1][j])//T[m][j]+1 for j in range(n) if T[m][j] > 0])
    y = [Q(big*(d-T[m][n+i])-T[m+1][n+i],d) for i in range(m)]
    return x,y,pivots


def solve(q,k,full='all'):
    cols,A,b,scale = system(q,k,full)
    x,y,count = optimize(A,b,[c[2] for c in cols])
    value = sum((v*cols[j][2] for j,v in x.items()), Q(0))/scale
    obj = {'table': [list(map(str,row)) for row in q], 'face': k+1,
           'library': full, 'uncovered': str(value), 'pivots':count,
           'paths':{key(cols[j]):str(v/scale) for j,v in x.items()},
           'dual':list(map(str,y))}
    verify(obj)
    return obj


def verify(obj):
    q = parse_table(obj['table'])
    k = obj['face']-1
    check(obj['library'] in ('all',True,False),'unknown library')
    cols,A,b,scale = system(q,k,obj['library'])
    index = {key(col):j for j,col in enumerate(cols)}
    x = {index[name]:Q(v) for name,v in obj['paths'].items()}
    y = list(map(Q,obj['dual']))
    value = Q(obj['uncovered'])
    check(len(y)==len(A) and all(v>=0 for v in x.values()), 'size/sign')
    for i,row in enumerate(A):
        check(sum(row[j]*v for j,v in x.items()) == Q(b[i],scale),'primal mismatch')
    check(sum(cols[j][2]*v for j,v in x.items()) == value, 'primal cost')
    for j,col in enumerate(cols):
        check(sum(y[i]*row[j] for i,row in enumerate(A) if row[j]) <= col[2],
              'dual infeasible: '+key(col))
    check(sum(v*t for v,t in zip(y,b)) == value*scale,'dual cost')
    return value


def main():
    p=ArgumentParser(description=__doc__)
    src=p.add_mutually_exclusive_group()
    src.add_argument('--table',type=Path,help='5x5 JSON matrix (marginals q)')
    src.add_argument('--epsilon',default='1/10',help='add unit 12341 cycle to this symmetric floor')
    src.add_argument('--verify',type=Path,help='check certificate without solving')
    p.add_argument('--face',type=int,choices=range(1,6),default=5)
    library=p.add_mutually_exclusive_group()
    library.add_argument('--basic',action='store_true',help='earlier path library without PC and PP')
    library.add_argument('--restricted',action='store_true',help='earlier path library with PC and PP, not PPP')
    p.add_argument('--save',type=Path,help='write a new certificate JSON; refuse to overwrite')
    a=p.parse_args()
    if a.verify:
        obj=json.loads(a.verify.read_text('utf-8-sig'))
        verify(obj)
    else:
        q=parse_table(json.loads(a.table.read_text('utf-8-sig'),parse_float=str)) if a.table else example(a.epsilon)
        obj=solve(q,a.face-1,False if a.basic else True if a.restricted else 'all')
    if a.save:
        with a.save.open('x',encoding='utf8') as f:
            json.dump(obj,f,ensure_ascii=False,indent=2)
            f.write('\n')
    print('library',{True:'restricted',False:'basic','all':'all'}[obj['library']],'face',obj['face'],'paths used',len(obj['paths']),'uncovered',obj['uncovered'])
    print('Exact primal and dual verified.')
    print('Covered by this library for 1 < p <= R5.' if Q(obj['uncovered'])==0 else
          'Cycle costs alone leave a residual. Run cycles.py for the additional wall test.')


if __name__=='__main__':
    main()
