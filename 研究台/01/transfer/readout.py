"""Largest subcode recoverable from either of two known integer readouts.
The receiver knows which readout was received. Both input pools are fixed,
and individually independent. No restriction on repeated integer labels.
Only the standard library is needed. SPDX-License-Identifier: Apache-2.0.
"""
from __future__ import annotations
from collections import deque
import argparse,json
from pathlib import Path


def require(ok,msg):
    if not ok:raise ValueError(msg)


def integer_array(a):
    return type(a) is list and len(a)>0 and all(type(x) is int for x in a)


def setup(doc):
    """Return original dimensions and each representative cell: (i,j,u,v)."""
    require(type(doc) is dict,'expected an object')
    if set(doc)=={'tables'}:
        tables=doc['tables']
        require(type(tables) is list and len(tables) in (1,2),'provide one or two tables')
        require(all(type(T) is list and T and all(integer_array(row) for row in T)
                    for T in tables),'nonempty integer matrices required')
        m,n=len(tables[0]),len(tables[0][0])
        require(all(len(T)==m and all(len(row)==n for row in T) for T in tables),
            'matrix dimensions differ')
        a,b=tables[0],tables[-1]
        cells=[(i,j,a[i][j],b[i][j]) for i in range(m) for j in range(n)]
        return m,n,m,n,cells,len(tables)
    require(set(doc)=={'left','right','forms'},'use left, right, forms OR tables only')
    left,right,forms=doc['left'],doc['right'],doc['forms']
    require(integer_array(left) and integer_array(right),'nonempty integer labels required')
    require(type(forms) is list and len(forms) in (1,2) and
            all(integer_array(r) and len(r)==2 for r in forms),'one or two integer pairs required')
    (a,b),(c,d)=forms[0],forms[-1]
    X,Y={},{}
    for i,x in enumerate(left):X.setdefault(x,i)
    for j,y in enumerate(right):Y.setdefault(y,j)
    cells=[(X[x],Y[y],a*x+b*y,c*x+d*y) for x in sorted(X) for y in sorted(Y)]
    return len(left),len(right),len(X),len(Y),cells,len(forms)


def monotone_floor(m,n,cells):
    # Form mode uses distinct labels in sorted order, table mode original indices.
    def direction(deltas):
        sign=0
        for diff in deltas:
            if not diff or diff*sign<0:return 0
            sign=1 if diff>0 else -1
        return sign or 1
    orient=[]
    for c in (2,3):
        u=direction(cells[k+n][c]-cells[k][c] for k in range((m-1)*n))
        v=direction(cells[k+1][c]-cells[k][c] for k in range(m*n) if k%n!=n-1)
        if not u or not v:return None
        orient.append(u*v)
    if min(m,n)==1:return m*n
    return m+n-(1 if orient[0]==orient[1] else 2)


def solve(doc):
    rows,cols,m,n,cells,count=setup(doc)
    adj={}
    for i,j,u,v in cells:adj.setdefault(u,{}).setdefault(v,[i,j])
    left={};right={}

    def augment(roots):
        # Breadth-first alternating forest, with no recursion or bit-width bound.
        queue=deque(roots)
        touched=set(queue);parent={}
        while queue:
            u=queue.popleft()
            for v in adj[u]:
                if v in parent or left.get(u)==v:continue
                parent[v]=u
                if v not in right:
                    while True:
                        a=parent[v]
                        old=left.get(a)
                        left[a]=v;right[v]=a
                        if old is None:return None
                        v=old
                else:
                    a=right[v]
                    if a not in touched:
                        touched.add(a);queue.append(a)
        return touched,set(parent)

    for u in adj:augment([u])
    closure=augment([u for u in adj if u not in left])
    if closure is None:raise ArithmeticError('augmenting path remained')
    U,V=closure
    cover1=sorted(set(adj)-U);cover2=sorted(V)
    if len(cover1)+len(cover2)!=len(left):raise ArithmeticError('duality failure')
    lower=monotone_floor(m,n,cells)
    if lower is not None and len(left)<lower:raise ArithmeticError('geometric certificate')
    return dict(shape=[rows,cols],grid=[m,n],readouts=count,
                monotone_floor=lower,optimum=len(left),
                chosen=[dict(cell=adj[u][v],values=[u,v]) for u,v in sorted(left.items())],
                cover={'first':cover1,'second':cover2})


def family(m,n,same=False):
    """Examples attaining the universal lower bound, all nondegenerate dimensions."""
    require(type(m) is int and type(n) is int and m>0 and n>0,'positive sizes required')
    other=[1,1] if same else [max(1,n-1),-max(1,m-1)]
    return dict(left=list(range(m)),right=list(range(n)),forms=[[1,1],other])


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('input',type=Path,nargs='?')
    cli.add_argument('--sharp',nargs=2,type=int,metavar=('M','N'))
    cli.add_argument('--same',action='store_true',help='use the same sum in the sharp example')
    args=cli.parse_args()
    if (args.input is None)==(args.sharp is None) or args.same and not args.sharp:
        cli.error('supply one input file or --sharp M N [--same]')
    try:
        data=family(*args.sharp,same=args.same) if args.sharp else json.loads(args.input.read_bytes())
        print(json.dumps(solve(data),indent=2))
    except (ValueError,OSError) as e:cli.error(str(e))
