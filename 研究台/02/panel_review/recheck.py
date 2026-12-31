"""Exact symbolic replay of the panel on small price prefixes.
Python 3.10+ standard library only. All tests use the implementation as data supplier;
the polynomial and comparison oracles below do not use its evaluation or rank routines.
"""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from pathlib import Path
import sys,json,random
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
sys.path.insert(0,str(ROOT.parent/'realize'))
from realize import solve,parse,first_returns
from panel import panel
from pivots import pivots
from lex_panel import lex_panel,ordered

def need(ok,*args):
    if not ok:raise ArithmeticError(*args)

def words(cost,bound):
    queue=['']
    for w in queue:
        for a in cost:
            v=w+a
            if sum(cost[x] for x in v)<=bound:queue.append(v)
    return queue[1:]

def price(w,c):
    return sum(c[a] for a in w)

def tup(t):return tuple(t[k] for k in ('cost','word','row','column'))

def value(a):
    x=F(a);return {():x} if x else {}

def compose(row,M):
    # Polynomials in independent pivot coordinates; monomial = sorted index list.
    res=[]
    for col in zip(*M):
        d={}
        for p,q in zip(row,col):
            if not p or not q:continue
            for a,x in p.items():
                for b,y in q.items():
                    k=tuple(sorted(a+b))
                    d[k]=d.get(k,0)+x*y
        res.append({k:v for k,v in d.items() if v})
    return res

def stairs(case,ref):
    """Compute a triangular basis using direct cross-rectangle operations."""
    probes=lex_panel(case)['probes']
    rr=ordered(ref,case)
    L=rr['certificate']['left'];R=rr['certificate']['right']
    U=first_returns(parse(case)[5])
    cols=[tuple([a['word'],a['index']]) for a in R]
    basis={};piv=[]
    for i,t in enumerate(L):
        x,s=t['word'],t['index']
        raw=[U[x+y][s][j] for y,j in cols if x+y in U]
        coeff=[F(i==j) for j in range(i+1)]
        for k,(vec,a) in sorted(basis.items()):
            if k>=len(raw):break
            factor=raw[k]/vec[k]
            if not factor:continue
            raw=[z-factor*w for z,w in zip(raw,vec)]
            for l,v in enumerate(a):coeff[l]-=factor*v
        k=next(l for l,x in enumerate(raw) if x)
        basis[k]=raw,coeff
        piv.append(dict(coefficients=coeff,suffix=list(cols[k]),diagonal=raw[k]))
    where={tuple(row['suffix']):j for j,row in enumerate(piv)}
    tree={(t['word'],t['index']) for t in L}
    for q in probes:
        w,u,v=q['word'],q['row'],q['column'];j=0
        while j<len(w)-1 and (w[:j+1],u) in tree:j+=1
        k=where[w[j+1:],v] if j<len(w)-1 else None
        q.update(pivot=k,diagonal=1 if k is None else piv[k]['diagonal'])
    return dict(probes=probes,pivots=piv)

def symbolic(case,counts,refined):
    reference=solve(case)
    case=dict(case,cap=reference['hidden_rank'])
    costs=case['costs']
    answer=stairs(case,reference) if refined else pivots(case)
    labels=[tup(k) for k in answer['probes']]
    check=panel(case)
    if refined:
        need([k[0] for k in labels]==[tup(k)[0] for k in check['probes']],'changed costs')
    else:need(labels==[tup(k) for k in check['probes']],'pivot/greedy disagreement')
    need(len(labels)==reference['free_parameters'],'parameter count')
    M={a:[[value(x) for x in z] for z in arr] for a,arr in reference['realization'].items()}
    left=reference['certificate']['left']
    b=case['visible'];n=b+len(left)
    tree={(x['word'],x['index']):b+i for i,x in enumerate(left)}
    diag={}
    for i,d in enumerate(answer['probes']):
        label=tup(d);diag[label]=(i,F(d['diagonal']))
        c,w,u,v=label
        k=0
        while k<len(w)-1 and (w[:k+1],u) in tree:k+=1
        source=tree[w[:k],u] if k else u
        cell=M[w[k]][source]
        if d['pivot'] is None:
            need(k==len(w)-1,'not an endpoint')
            cell[v][(i,)]=F(1)
        else:
            el=answer['pivots'][d['pivot']]
            need([w[k+1:],v]==el['suffix'],'non-canonical word')
            for j,x in enumerate(el['coefficients']):
                if F(x):cell[b+j][(i,)]=F(x)
    # Evaluate all short words plus all probe words from scratch. This is
    # independent of the first-return triangle and uses the full state space.
    end=max((e[0] for e in labels),default=case['limit'])
    complete=words(costs,min(6,end))
    trial=set(complete)|{x[1] for x in labels}|set(case['returns'])
    todo=sorted({w[:j] for w in trial for j in range(1,len(w)+1)},key=lambda w:(len(w),w))
    for u in range(b):
        cache={'':[value(int(j==u)) for j in range(n)]}
        for w in todo:
            out=cache[w]=compose(cache[w[:-1]],M[w[-1]])
            for v,z in enumerate(out[:b]):
                target=price(w,costs),w,u,v
                counts['symbolic_ordinates']+=1
                if w in case['returns']:
                    need(z==value(case['returns'][w][u][v]),'prefix changed',target)
                if target in diag:
                    i,k=diag[target]
                    need(k!=0 and z.get((i,),F(0))==k,'bad pivot',target,diag[target],z)
                    counts['diagonal_checked']+=1
                for ids,coeff in z.items():
                    if not ids:continue
                    last=labels[ids[-1]]
                    need(last[0]<=target[0],'expensive variable leaks',case,target,ids,labels)
                    if target in diag:
                        need(last<=target and (last<target or len(ids)==1),'nontriangular',case,target,ids,labels)
                    elif last>target:
                        need(not refined,'refined order fails',case,target,last)
                        counts['same_cost_later_outside_panel']+=1
                    need(len(ids)==1 or labels[ids[-2]][0]<target[0],'quadratic within layer',target,ids)
                    if last[0]==target[0] and last<target:counts['same_cost_earlier']+=1
                    counts['nonconstant_monomials']+=1
                    if len(ids)>1:counts['nonlinear_in_cheap']+=1
                    counts['max_degree']=max(counts['max_degree'],len(ids))
    counts['prefixes']+=1

def make_case(c,N,b,alphabet,cells):
    vals=iter(cells)
    return dict(cap=1000,costs=c,limit=N,visible=b,returns={
        w:[[next(vals) for j in range(b)] for i in range(b)] for w in alphabet})

def run(refined):
    counts=Counter()
    for c,N,b in [({'A':1,'B':1},2,1),({'A':1,'B':2},3,1),
                  ({'A':1,'B':2,'C':2},3,1),({'A':2,'B':3},6,1),
                  ({'A':1,'B':1,'C':2},2,1)]:
        alphabet=words(c,N)
        for cells in product((0,1),repeat=len(alphabet)):
            symbolic(make_case(c,N,b,alphabet,cells),counts,refined)
    counts['exhaustive_binary_prefixes']=counts['prefixes']
    rng=random.Random(839298)
    for i in range(100):
        c,N,b=rng.choice([({'A':1,'B':2},3,2),({'A':1,'B':2,'C':2},3,1),
                          ({'A':1,'B':1},3,2),({'A':2,'B':2},5,2),
                          ({'A':1,'B':3},4,1),({'A':2,'B':3},5,1)])
        vals=words(c,N)
        cells=[str(F(rng.randint(-3,3),rng.randrange(1,4))) if rng.random()<0.5 else 0 for _ in range(b*b*len(vals))]
        symbolic(make_case(c,N,b,vals,cells),counts,refined)
    return dict(counts)
def example():
    case=json.loads((ROOT/'tie.json').read_bytes())
    ref=panel(case);alt=lex_panel(case)
    W=lambda t:[p['word'] for p in t['probes']]
    need(W(ref)[8]=='AAABA' and W(alt)[8]=='AAAAB','tie order')
    def test(T,w):
        row=[F(int(j==0)) for j in range(4)]
        for a in w:
            row=[sum(x*F(y) for x,y in zip(row,col)) for col in zip(*T[a])]
        return row[0]
    for value in ['0','1','-3/7','51/2']:
        v=[0]*8+[value]+[0]*3
        M=panel(case,v)['realization']
        need([test(M,w) for w in W(ref)]==list(map(F,v)),'default recovery')
        need(test(M,'AAAAB')==F(value),'reverse dependency')
        U=lex_panel(case,v[:9])
        need(U['next']['word']=='AABAB','refined next')
        need([r['values'][0][0] for r in U['determined']]==[value,value,None],'certified prefix')
        V=lex_panel(case,v)['completion']
        need([test(V,w) for w in W(alt)]==list(map(F,v)),'refined recovery')
    return dict(default=W(ref),refined=W(alt),test_values=4)

if __name__=='__main__':
    print(json.dumps(dict(default=run(False),refined=run(True),tie=example()),indent=2))
