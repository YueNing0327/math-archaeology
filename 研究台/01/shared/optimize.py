"""Exact shared-randomness game for binary classes of up to four coordinates.
Seed: deterministic table with the greatest number of hits, if available.
Separation: search for a table with strictly lower dual loss. No LP packages required.
"""
from __future__ import annotations
from functools import lru_cache
from itertools import product
from pathlib import Path
import argparse,json,sys
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'decoder'))
from decoder import read_input,Problem
from margin import simplex

def fit(s,p):
    return all(b=='?' or b==a for a,b in zip(s,p))

def solve(H,round_limit=400,verbose=False):
    if not H or not 1<=len(H[0])<=4 or len(H)!=len(set(H)):raise ValueError('supply distinct binary words of common length 1..4')
    n=len(H[0])
    rows,w,k=read_input({'concepts':H,'k':1})
    N=len(rows)
    keys=['?'*n]+['?'*i+c+'?'*(n-i-1) for i in range(n) for c in '01']
    words=[''.join(t) for t in product('01',repeat=n)]
    columns=[{h:sum(1<<i for i,s in enumerate(rows) if fit(s,k) and fit(h,s)) for h in words if fit(h,k)} for k in keys]
    options=[[(j,h,B) for j,C in enumerate(columns) for h,B in C.items() if B>>i&1] for i in range(N)]
    complete=sum(1<<i for i,s in enumerate(rows) if '?' not in s)
    full=(1<<N)-1
    def price(weights,d):
        mandatory=sum(1<<i for i,w in enumerate(weights) if w)
        order=sorted(range(N),key=lambda i:(rows[i].count('?'),-weights[i],i))
        @lru_cache(120000)
        def choose(active,free,budget,slack):
            if active==0:return ()
            if (active & mandatory & complete).bit_count()>free.bit_count()+budget:return None
            if (active & complete).bit_count()>free.bit_count()+slack:return None
            if not free:
                if active.bit_count()<=slack and sum(weights[i] for i in order if active>>i&1)<=budget:return ()
                return None
            i=next(i for i in order if active>>i&1)
            cand=[(j,h,B) for j,h,B in options[i] if free>>j&1]
            cand.sort(key=lambda x:-(active&x[2]).bit_count())
            for j,h,B in cand:
                sol=choose(active&~B,free^(1<<j),budget,slack)
                if sol is not None:return ((j,h),)+sol
            if budget>=weights[i] and slack:
                return choose(active^(1<<i),free,budget-weights[i],slack-1)
            return None
        def attempt(start,slack):
            T=choose(start,(1<<len(keys))-1,d-1,slack)
            if T is None:return None
            assign=dict(T);remain=full
            for j,h in assign.items():remain&=~columns[j][h]
            for j in range(len(keys)):
                if j not in assign:
                    h=max(columns[j],key=lambda h:(columns[j][h]&remain).bit_count())
                    assign[j]=h
                    remain&=~columns[j][h]
            missed=tuple(i for i in range(N) if remain>>i&1)
            if sum(weights[i] for i in missed)>=d:raise ArithmeticError('pricing')
            return missed,{keys[j]:h for j,h in assign.items()}
        try:
            best=attempt(mandatory,N)
            if best is not None:
                for slack in range(1,min(3,len(best[0]))):
                    trial=attempt(full,slack)
                    if trial is not None:return trial
            return best
        finally:choose.cache_clear()
    P=Problem(rows,w,k,500000)
    plan=P.search(True)
    if plan is not None:return dict(H=H,perfect=P.render(plan)['table'])
    basis={}
    for it in range(round_limit):
        m=len(basis)
        if m==0:z,d,W=0,1,[0]*N
        else:
            A=[[int(i in C) for C in basis]+[1] for i in range(N)]
            z,d,sol,dual,_=simplex(A,[1]*m,50000)
            W=[dual.get(m+i,0) for i in range(N)]
            if sum(W)!=z:raise ArithmeticError('LP')
        if verbose:print('columns',m,'packing',z,d,flush=True,file=sys.stderr)
        c=price(W,d)
        if c is None:
            return dict(H=H,z=z,d=d,dual={r:a for r,a in zip(rows,W) if a},
                        mix=[dict(tickets=sol[i],fail=[rows[j] for j in c],table=basis[c]) for i,c in enumerate(basis) if sol.get(i,0)>0])
        if not c[0] or c[0] in basis:raise ArithmeticError('duplicate or unexpected perfect table')
        basis[c[0]]=c[1]
    raise RuntimeError('column limit; no optimum certified')

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('concepts',nargs='+')
    ap.add_argument('--limit',type=int,default=400)
    ap.add_argument('--verbose',action='store_true')
    a=ap.parse_args()
    print(json.dumps(solve(a.concepts,a.limit,a.verbose),indent=2))
