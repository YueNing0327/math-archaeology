"""Independent reference checks for switches.py. Python standard library only.

Uses direct evaluation on an interpolation grid for binary tensors up to order
four, exhaustive cut sets for other tensors, and dense integer row elimination.
Does not call the optimizer's subroutines to decide the reference values.
"""
from __future__ import annotations
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product, permutations
from math import comb, lcm, prod
from functools import lru_cache
from pathlib import Path
import argparse
import json
import random
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import switches


def check(ok,*args):
    if not ok:
        raise ValueError(args)


@lru_cache(None)
def allcuts(n):
    out=[]
    for k in range(n):
        for cuts in combinations(range(1,n),k):
            points=(0,)+cuts+(n,)
            out.append((cuts,tuple(b-a for a,b in zip(points,points[1:]))))
    return out


@lru_cache(None)
def binary_grid(n):
    words=[''.join(q) for q in product('AB',repeat=n)]
    tables=[]
    for cuts,lens in allcuts(n):
        # (1,u) with u=1..t+1 for a run of length t detects every
        # homogeneous binary polynomial of degree t on that run.
        vals=[]
        for point in product(*(range(1,j+2) for j in lens)):
            scale=[z for z,w in zip(point,lens) for _ in range(w)]
            vals.append([prod(w for w,b in zip(scale,s) if b=='B') for s in words])
        tables.append((cuts,lens,vals))
    return words,tables


def binary_ok(n,C):
    w,tables=binary_grid(n)
    v=[(w.index(s),a) for s,a in C.items()]
    return [(cuts,lens) for cuts,lens,vals in tables
            if any(sum(row[i]*a for i,a in v) for row in vals)]


def symbolic_ok(n,C):
    good=[]
    for cuts,lens in allcuts(n):
        forms=Counter()
        ind=[i for i,j in enumerate(lens) for _ in range(j)]
        for s,a in C.items():
            forms[tuple(sorted(zip(ind,s)))] += a
        if any(forms.values()):
            good.append((cuts,lens))
    return good


def dense_rank(C,i):
    L=sorted({s[:i] for s in C})
    R=sorted({s[i:] for s in C})
    rows=[[C.get(u+v,0) for v in R] for u in L]
    out=0
    for j in reversed(range(len(R))):
        a=next((k for k,t in enumerate(rows) if t[j]!=0),None)
        if a is None:continue
        v=rows.pop(a)
        out+=1
        for k,r in enumerate(rows):
            if r[j]:
                rows[k]=[r[l]*v[j]-v[l]*r[j] for l in range(j)]
    return out


def verify_value(C,abc,sol,possible):
    lens=tuple(sol['lengths'])
    check(lens in (v for _,v in possible),'bad partition',lens,C)
    Z=sol['witness']
    check(len(Z)==len(lens),'bad witness length')
    values=[]
    for W,t in zip(Z,lens):
        check(set(W)==set(abc),W)
        v={s:Q(a) for s,a in W.items()}
        check(all(a>0 for a in v.values()) and sum(v.values())==1,'simplex',v)
        check(lcm(*(a.denominator for a in v.values()))<=len(abc)+t,'denominator')
        values.extend([v]*t)
    total=sum(Q(c)*prod(q[x] for q,x in zip(values,w)) for w,c in C.items())
    check(total==Q(sol['value'])!=0,C,total,sol['value'])


def determinant_chunks(abc,chunks):
    out={'':1}
    for t in chunks:
        tail={}
        for p in permutations(abc[:t]):
            inversions=sum(x>y for i,x in enumerate(p) for y in p[i+1:])
            tail[''.join(p)]=(-1)**inversions
        out={w+z:b*c for w,b in out.items() for z,c in tail.items()}
    return out


def alternating_shape(C,ranks,n):
    # Splitting at all rank-one cuts is intrinsic. Within each resulting
    # block test the actual alternating law and support dimension.
    ind=[i for i,r in enumerate(ranks,1) if r==1]
    points=[0]+ind+[n]
    lengths=[b-a for a,b in zip(points,points[1:])]
    if max(lengths)>min(lengths)+1:return False
    for a,b in zip(points,points[1:]):
        if b-a>1 and ranks[a]!=b-a:return False
        for i in range(a,b-1):
            for w,v in C.items():
                sw=w[:i]+w[i+1]+w[i]+w[i+2:]
                if C.get(sw,0)!=-v:return False
    return True


def audit(abc,C,prices=None,direct=False):
    doc={'alphabet':abc,'coefficients':{w:str(a) for w,a in C.items()}}
    if prices is not None:doc['prices']=[str(v) for v in prices]
    got=switches.solve(doc)
    n=len(next(iter(C)))
    possible=binary_ok(n,C) if direct else symbolic_ok(n,C)
    if direct:check(possible==symbolic_ok(n,C),'grid and coefficients disagree',C)
    d=len(possible[0][0])
    check(d==got['cuts']==len(got['lengths'])-1,got,C)
    check(tuple(got['greedy_lengths'])==max(z[1] for z in possible),'prefix rule',C)
    verify_value(C,abc,got,possible)
    ranks=[dense_rank(C,i) for i in range(1,n)]
    check(ranks==got['ranks'],ranks,C,got['ranks'])
    if prices is not None:
        net=min((sum(prices[i-1] for i in cuts),len(cuts)) for cuts,lens in possible)
        P=got['priced']
        check(net==(Q(P['cost']),len(P['lengths'])-1),net,P)
        verify_value(C,abc,P,possible)
    budget=sum(ranks)
    check(budget>=3*d-1 and budget>=n+d-1,'weak bound',C)
    check(got['sharp_by_order']==alternating_shape(C,ranks,n),'equality criterion',C,ranks)
    return d


def reference_rank(chunks):
    return [prod(comb(t,max(0,min(j-sum(chunks[:i]),t))) for i,t in enumerate(chunks))
            for j in range(1,sum(chunks))]


def exhaustive(quick=False):
    counts=Counter()
    for n in range(1,4):
        words=binary_grid(n)[0]
        for tup in product((-1,0,1),repeat=len(words)):
            if not any(tup):continue
            C={w:c for w,c in zip(words,tup) if c}
            d=audit('AB',C,[j+1 for j in range(n-1)],True)
            counts[f'binary_order_{n}']+=1
    words=binary_grid(4)[0]
    for p in range(1,3 if quick else 5):
        for W in combinations(words,p):
            for signs in product((-1,1),repeat=p-1):
                C=dict(zip(W,(1,)+signs))
                audit('AB',C,[1,5,1],True)
                counts['binary_order_4_first_positive']+=1
    return counts


def finite_ticket_tests(rng,totals,quick):
    for m in [1,2,3]:
        abc='ABC'[:m]
        for n in range(1,6 if m<=2 else 5):
            for q in range(5):
                D=m+q
                vectors=[v for v in product(range(1,D+1),repeat=m) if sum(v)==D]
                for j in range(2 if quick else 5):
                    words=[''.join(t) for t in product(abc,repeat=n)]
                    if j==0 and m>1:
                        C={w:prod((D if a=='A' else 0)-(i%(q+1)+1)
                                  for i,a in enumerate(w)) for w in words}
                    elif j==1 and m>1 and n>=2:
                        C=determinant_chunks(abc,[min(m,n)]+[1]*(n-min(m,n)))
                    else:
                        C={w:rng.choice([-3,-1,2]) for w in rng.sample(words,min(len(words),7))}
                    prices=[Q(rng.randrange(6),rng.randrange(1,5)) for i in range(n-1)]
                    dp=switches.solve(dict(alphabet=abc,coefficients=C,tickets=D,prices=[str(v) for v in prices]))
                    A=dp['ticketed']
                    def works(w):
                        return sum(v*prod(w[k][abc.index(x)] for k,x in enumerate(s))
                                   for s,v in C.items())!=0
                    feasible=[]
                    for cuts,lens in allcuts(n):
                        if any(works([v for v,t in zip(pt,lens) for _ in range(t)])
                               for pt in product(vectors,repeat=len(lens))):
                            feasible.append((cuts,lens))
                    check(bool(feasible)==A['possible'],'ticket feasibility',C,m,n,q)
                    if feasible:
                        opt=min((sum(prices[i-1] for i in cuts),len(cuts)) for cuts,z in feasible)
                        check(opt==(Q(A['cost']),A['cuts']),'ticket optimum',C,m,n,q)
                        if q>=2:
                            check(len(feasible[0][0])<=n-(n+m-1)//m,'finite best worst')
                        if j==0 and q and m>1:
                            check(len(feasible[0][0])==(n+q-1)//q-1,'rank one bound')
                        for P,V in zip(A['witness'],A['counts']):
                            check(sum(V.values())==D and min(V.values())>0,'tickets')
                            check(all(Q(v)==Q(V[a],D) for a,v in P.items()),'ticket law')
                        R=dict(A)
                        # The unconstrained test also checks a smaller denominator
                        # bound that is deliberately not imposed on fixed tickets.
                        lengths=tuple(R['lengths'])
                        check(lengths in (v for _,v in feasible),'ticket lengths')
                        values=[p for p,t in zip(R['witness'],lengths) for _ in range(t)]
                        val=sum(c*prod(Q(z[x]) for z,x in zip(values,w)) for w,c in C.items())
                        check(val and val==Q(A['value']),'ticket value')
                    totals['fixed_ticket_grids']+=1


def main(quick):
    rng=random.Random(543215)
    totals=exhaustive(quick)
    for n in range(1,10):
        for m in (1,2,3,4):
            abc='ABCD'[:m]
            family=[(L,reference_rank(L)) for _,L in allcuts(n) if max(L)<=m]
            floor={}
            for L,rs in family:
                d=n-len(L)
                floor[d]=min(sum(rs),floor.get(d,sum(rs)))
            for d,F in floor.items():
                check(switches.cost_floor(n,d)==F,'formula',n,d)
                totals['orders_letters_cuts']+=1
            for h in range(2**n):
                opt=max((d for d,v in floor.items() if v<=h),default=None)
                check(switches.max_cuts(n,m,h)==opt,'inverse',m,n,h)
                totals['budget_thresholds']+=1
            for _ in range(50):
                caps=[rng.choice([1,2,3,4,6,10]) for i in range(n-1)]
                prices=[Q(rng.randrange(8),rng.randrange(1,5)) for i in range(n-1)]
                pairs=[(sum(c for c,x in zip(prices,r) if x!=1),n-len(L))
                       for L,r in family if all(q<=u for q,u in zip(r,caps))]
                sol=switches.layout(caps,m,prices)
                check(max(pairs)==(Q(sol['maximum_cost']),sol['cuts_in_witness']),'cap optimum')
                check(reference_rank(sol['determinant_chunks'])==sol['witness_ranks'],'rank witness')
                check(all(x<=y for x,y in zip(sol['witness_ranks'],caps)),'cap failed')
                totals['pointwise_price_cases']+=1
                if n<=6 and _<3:
                    C=determinant_chunks(abc,sol['determinant_chunks'])
                    z=switches.solve({'coefficients':C,'alphabet':abc,'prices':[str(x) for x in prices]})
                    check(z['priced']['cost']==sol['maximum_cost'] and z['ranks']==sol['witness_ranks'],'synthesis')
                    totals['cap_to_tensor_roundtrips']+=1
    for n in range(1,8):
        for m in (2,3,4):
            abc='ABCD'[:m]
            for _ in range(8 if quick else 24):
                C={''.join(rng.choices(abc,k=n)):Q(rng.choice((-3,-2,-1,1,2,3)),rng.randrange(1,8))
                   for j in range(15)}
                audit(abc,C,[Q(rng.randrange(6),rng.randrange(1,5)) for _ in range(n-1)])
                totals['rational_sparse']+=1
    for n in range(1,8):
        for L in set(lens for C,lens in allcuts(n) if max(lens)<=4):
            abc='ABCD'
            C=determinant_chunks(abc,L)
            d=audit(abc,C,[1]*(n-1))
            check(d==n-len(L),'volume d')
            totals['determinant_products']+=1
    for name in ['example','greedy']:
        d=json.loads((HERE/(name+'.json')).read_bytes())
        audit(d['alphabet'],d['coefficients'],d.get('prices'))
        totals['examples']+=1
    bad=[{}, {'coefficients':{'A':0}}, {'coefficients':{'':1}},
         {'coefficients':{'AA':1,'A':1}}, {'coefficients':{'AA':'1/0'}},
         {'coefficients':{'AA':1},'alphabet':'ABBA'}, {'coefficients':{'AA':True}},
         {'coefficients':{'AA':0.1}}, {'coefficients':{'AA':1},'prices':[-1]},
         {'coefficients':{'AA':1},'prices':[0,1]}, {'coefficients':{'AB':1},'alphabet':'A'}]
    for doc in bad:
        try:switches.solve(doc)
        except ValueError:totals['invalid_rejections']+=1
        else:raise AssertionError(doc)
    finite_ticket_tests(rng,totals,quick)
    exact=json.loads((HERE/'tickets.json').read_bytes())
    ex=switches.solve(exact)
    check(ex['cuts']==0 and ex['ticketed']['cuts']==2,'ticket example')
    return dict(ok=True,quick=quick,cases=dict(totals))


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--quick',action='store_true')
    args=ap.parse_args()
    print(json.dumps(main(args.quick),indent=2))
