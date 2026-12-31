"""Exact, precommitted, cost-layer diagnostic panel for all minimal completions.

Not for larger unknown hidden dimension: when cap is slack, select the minimum
class explicitly. Returns are observed raw (not first-return) matrix entries.
"""
from __future__ import annotations
from collections import Counter,defaultdict
from pathlib import Path
from fractions import Fraction as F
import argparse,json,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from realize import (RowSpace, forecast, solve, word_cost, rational, serialize,
                     multiply, require, _unique_object)


def suffix_col(model,b,w,j):
    col=[[r[j]] for r in model[w[-1]][b:]]
    for a in reversed(w[:-1]):
        col=multiply([row[b:] for row in model[a][b:]],col)
    return [u[0] for u in col]


def dot(a,b):
    return sum((x*y for x,y in zip(a,b)),F(0))


def group_slots(slots,b):
    # A direct output entry or one row of an opening/hidden transition.
    groups=defaultdict(list)
    for i,s in enumerate(slots):
        label=s['mode'],s['row'],min(b,s['start'])
        groups[label].append(i)
    return groups


def gradient(model,b,suffix,terminal,slots,keys):
    if not suffix:return [F(1)]
    col=suffix_col(model,b,suffix,terminal)
    return [dot(map(F,slots[t]['direction']),col[slots[t]['start']-b:]) for t in keys]


def construct(answer):
    b,c,N=answer['visible'],answer['costs'],answer['limit']
    L,R=[answer['certificate'][name] for name in ('left','right')]
    model={a:[list(map(F,row)) for row in M] for a,M in answer['realization'].items()}
    slots=answer['directions']
    trials=[]
    for label,keys in group_slots(slots,b).items():
        mode,i,z=label
        x,s=('',i) if i<b else (L[i-b]['word'],L[i-b]['index'])
        if z<b:
            candidates=[('',z)]
        else:
            candidates=sorted([(v['word'],v['index']) for v in R],
                              key=lambda pair:(word_cost(pair[0],c),*pair))
        basis=RowSpace()
        for y,t in candidates:
            w=x+mode+y
            price=word_cost(w,c)
            if price<=N:continue
            row=gradient(model,b,y,t,slots,keys)
            if basis.insert(row,keep=False)[0]:
                trials.append((price,w,s,t,label,y))
        if len(basis.pivots)!=len(keys):
            raise ArithmeticError("insufficient pivot directions")
    trials.sort()
    if len({a[:4] for a in trials})!=len(slots):
        raise ArithmeticError("panel size mismatch")
    return trials


def update(model,slots,keys,coeff):
    for idx,u in zip(keys,coeff):
        if u:
            s=slots[idx]
            row=model[s['mode']][s['row']]
            for j,v in enumerate(s['direction']):
                row[s['start']+j]+=u*F(v)


def recover(answer,plans,values):
    slots,b=answer['directions'],answer['visible']
    params=[F(0)]*len(slots)
    model={a:[list(map(F,row)) for row in M] for a,M in answer['realization'].items()}
    groups=group_slots(slots,b)
    # Keep independent parameter changes that preserve earlier answers.
    directions={}
    for value,(price,w,s,t,label,y) in zip(values,plans):
        keys=groups[label]
        if label not in directions:
            directions[label]=[[F(i==j) for j in range(len(keys))] for i in range(len(keys))]
        basis=directions[label]
        coeff=gradient(model,b,y,t,slots,keys)
        gain=[dot(v,coeff) for v in basis]
        pivot=next((j for j,alpha in enumerate(gain) if alpha),None)
        if pivot is None:raise ArithmeticError("panel lost rank")
        vec=[a/gain[pivot] for a in basis[pivot]]
        baseline=F(forecast(model,b,w)['all_returns'][s][t])
        change=[(value-baseline)*a for a in vec]
        update(model,slots,keys,change)
        for j,delta in zip(keys,change):
            params[j]+=delta
        directions[label]=[[a-f*x for a,x in zip(v,vec)]
                           for j,(v,f) in enumerate(zip(basis,gain)) if j!=pivot]
    for value,(_,w,i,j,_,_) in zip(values,plans):
        if F(forecast(model,b,w)['all_returns'][i][j])!=value:
            raise ArithmeticError("panel inversion mismatch")
    return params,model


def panel(doc,values=None,*,minimum=False):
    require('parameters' not in doc,"supply a prefix, not an already chosen chart point")
    answer=solve(doc)
    require(answer['status']!='inconsistent',"inconsistent prefix")
    b,r=answer['visible'],answer['hidden_rank']
    require(r==answer['cap'] or minimum,
            "cap exceeds the minimum: require --minimum or independently justify the exact dimension")
    plans=construct(answer)
    require(values is None or (type(values) is list and len(values)<=len(plans)),
            "need an ordered prefix of the panel responses")
    out=dict(visible=b,assumed_hidden_rank=r,restriction=(r!=answer['cap']),
             count=len(plans),cost_layers={str(k):n for k,n in sorted(Counter(v[0] for v in plans).items())},
             sum_of_query_costs=sum(v[0] for v in plans),
             probes=[dict(cost=c,word=w,row=i,column=j) for c,w,i,j,_,_ in plans])
    if values is not None:
        params,model=recover(answer,plans,[rational(x) for x in values])
        complete=(len(plans)==len(values))
        out.update(parameters=list(map(str,params)),remaining=len(plans)-len(values),
                   determined_through=None if complete else plans[len(values)][0]-1,
                   all_determined=complete,realization=serialize(model),
                   predictions=[forecast(model,b,w) for w in doc.get('predict',[])])
    return out


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('input',type=Path)
    cli.add_argument('--minimum',action='store_true')
    cli.add_argument('--answers',nargs='*',help='one rational per probe in listed order; prefixes accepted')
    opt=cli.parse_args()
    try:
        doc=json.loads(opt.input.read_text('utf-8-sig'),object_pairs_hook=_unique_object)
        print(json.dumps(panel(doc,opt.answers,minimum=opt.minimum),indent=2,ensure_ascii=False))
    except (OSError,ValueError) as exc:
        cli.error(str(exc))
