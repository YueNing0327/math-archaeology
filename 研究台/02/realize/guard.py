"""Confirm the entire boundary series against one proposed minimum realization.
Unlike panel.py the hidden-dimension upper bound may exceed its actual rank.
"""
from __future__ import annotations
import argparse,sys,json
from pathlib import Path
from itertools import product
from fractions import Fraction as F
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from realize import solve,require,word_cost,forecast,_unique_object,rational


def shape(doc):
    x=solve(doc)
    require(x['status']!='inconsistent','inconsistent prefix')
    b,c,N,r,d=x['visible'],x['costs'],x['limit'],x['hidden_rank'],x['cap']-x['hidden_rank']
    first=[('',i) for i in range(b)]
    L=first+[(t['word'],t['index']) for t in x['certificate']['left']]
    R=first+[(t['word'],t['index']) for t in x['certificate']['right']]
    lset,rset=set(L),set(R)
    left=[(s+a,i) for s,i in L for a in c if (s+a,i) not in lset]
    right=[(a+s,j) for s,j in R for a in c if (a+s,j) not in rset]
    m=len(c)
    f=(r+b)*m-r
    if len(left)!=f or len(right)!=f:raise ArithmeticError('tree')
    total=m*(r+b)**2-r*r
    for w in doc['returns']:
        # Unique normal form: take the longest tree prefix, leaving
        # one letter, then the longest suffix still leaving one.
        for i in range(b):
            s=0
            while s+1<len(w) and (w[:s+1],i) in lset:s+=1
            for j in range(b):
                t=len(w)
                while t-1>s and (w[t-1:],j) in rset:t-=1
                if t-s<=d+1:total-=1
    # total may temporarily be negative. Add the two-boundary cases.
    total+=f*f*(d if m==1 else (m**d-1)//(m-1))
    return x,L,R,left,right,total


def tests(x,L,R,left,right):
    c,b,N=x['costs'],x['visible'],x['limit']
    def make(w,i,j):
        cost=word_cost(w,c)
        if cost>N:yield (cost,w,i,j)
    for s,i in L:
        for a in c:
            for j in range(b):
                yield from make(s+a,i,j)
    for s,i in left:
        for t,j in R[b:]:
            yield from make(s+t,i,j)
    for k in range(x['cap']-x['hidden_rank']):
        for mid in product(c,repeat=k):
            v=''.join(mid)
            for s,i in left:
                for t,j in right:
                    yield from make(s+v+t,i,j)


def guard(doc,*,expand=False,observed=None):
    x,L,R,left,right,count=shape(doc)
    out=dict(visible=x['visible'],hidden_rank=x['hidden_rank'],cap=x['cap'],
             reference=x['realization'],additional_scalar_tests=count,
             full_price_cutoff=x['minimum_model_threshold'],
             count_before_removing_known=x['visible']*len(L)*len(x['costs'])
             +len(left)*x['hidden_rank']+len(left)*len(right)*(
             (x['cap']-x['hidden_rank']) if len(x['costs'])==1 else
             (len(x['costs'])**(x['cap']-x['hidden_rank'])-1)//(len(x['costs'])-1)))
    if expand or observed is not None:
        X={a:[list(map(F,row)) for row in m] for a,m in x['realization'].items()}
        plan=sorted(tests(x,L,R,left,right))
        if len(set(plan))!=count or len(plan)!=count:raise ArithmeticError('panel multiplicities')
        result=[]
        for cost,w,i,j in plan:
            v=forecast(X,x['visible'],w)['all_returns'][i][j]
            result.append(dict(word=w,row=i,column=j,cost=cost,expected=v))
        out.update(sum_of_query_costs=sum(k[0] for k in plan),probes=result)
        if observed is not None:
            require(type(observed) is list and len(observed)==count,'supply every planned scalar in order')
            bad=[i for i,(p,v) in enumerate(zip(result,observed)) if rational(p['expected'])!=rational(v)]
            out.update(matched=not bad,mismatch_indices=bad)
    return out


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('input',type=Path)
    cli.add_argument('--expand',action='store_true')
    cli.add_argument('--answers',type=Path,help='JSON list of queried scalars in order')
    a=cli.parse_args()
    try:
        doc=json.loads(a.input.read_text('utf-8-sig'),object_pairs_hook=_unique_object)
        values=json.loads(a.answers.read_bytes()) if a.answers else None
        print(json.dumps(guard(doc,expand=a.expand,observed=values),indent=2,ensure_ascii=False))
    except (ValueError,OSError) as e:cli.error(str(e))
