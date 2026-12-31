"""Unknown-overlap guarantee for assigning distinct labels after common losses. Python 3.10+."""
from __future__ import annotations
from argparse import ArgumentParser
from heapq import heappop,heappush
from itertools import product
import json

def solve(lengths, weights=None, lost=0):
    if not isinstance(lengths,list):raise ValueError('provide a list of menu length guarantees')
    n=len(lengths)
    if weights is None:weights=[1]*n
    if not isinstance(weights,list) or len(weights)!=n:raise ValueError('one weight per row')
    if any(type(x)!=int or x<0 for x in lengths+[lost]):raise ValueError('lengths and lost must be nonnegative integers')
    if any(type(x)!=int or x<=0 for x in weights):raise ValueError('positive integral weights required')
    available=[max(d-lost,0) for d in lengths]
    order=sorted(range(n),key=lambda i:(available[i],i))
    keep=[];deficit=0
    for rank,i in enumerate(order,1):
        deficit=max(deficit,rank-available[i])
        heappush(keep,(weights[i],-i))
        if len(keep)>available[i]:heappop(keep)
    selected=sorted((-j for _,j in keep),key=lambda i:(available[i],i))
    if len(selected)!=n-deficit or any(available[i]<j for j,i in enumerate(selected,1)):
        raise ArithmeticError('internal rank invariant')
    return dict(remaining_lower=available, guaranteed_count=len(selected),
                guaranteed_weight=sum(weights[i] for i in selected),
                selected_in_assignment_order=selected)

def assign(menus,removed,selection):
    """Choose greedily only after the actual menus and globally lost labels are known."""
    forbidden=set(removed)
    result=[]
    for i in selection:
        label=next(x for x in menus[i] if x not in forbidden)
        result.append((i,label))
        forbidden.add(label)
    return result

def verify():
    # All menus on three labels, four labelled rows. Enumerate all feasible assignments
    # as (row subset, label subset), never relying on greedy scheduling or nested menus.
    n,m=4,3
    W=list(product((1,3),repeat=n))
    weights=[[sum(w[i] for i in range(n) if h>>i&1) for h in range(1<<n)] for w in W]
    worst={};solutions={};families=cases=0
    for family in product(range(1<<m),repeat=n):
        families+=1
        lengths=tuple(x.bit_count() for x in family)
        masks=[{j for j in range(m) if bits>>j&1} for bits in family]
        partial={(0,0)}
        for i,menu in enumerate(masks):
            extra={(r|1<<i,s|1<<j) for r,s in partial for j in menu if not s>>j&1}
            partial.update(extra)
        for drop in range(1<<m):
            feasible={r for r,s in partial if not s&drop}
            removed={j for j in range(m) if drop>>j&1}
            for u,w in enumerate(W):
                key=(lengths,drop.bit_count(),u)
                if key not in solutions:
                    solutions[key]=solve(list(lengths),list(w),drop.bit_count())
                result=solutions[key]
                test=assign(masks,removed,result['selected_in_assignment_order'])
                if len(test)!=len({j for _,j in test}) or any(j in removed or j not in masks[i] for i,j in test):
                    raise ValueError('construction failed')
                score=max(weights[u][r] for r in feasible)
                worst[key]=min(worst.get(key,score),score)
                cases+=1
    for (lengths,lost,u),s in solutions.items():
        if worst[(lengths,lost,u)]!=s['guaranteed_weight']:raise ValueError((lengths,lost,u))
    return dict(rows=n,alphabet=m,weights_per_row=[1,3],families=families,
        family_loss_weight_cases=cases,sharp_minima=len(solutions),
        example=solve([1,3,3,3,5],[10,8,2,7,4],1))

if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('--verify',action='store_true')
    p.add_argument('--lengths',nargs='+',type=int)
    p.add_argument('--weights',nargs='+',type=int)
    p.add_argument('--lost',type=int,default=0)
    flags=p.parse_args()
    if not flags.verify and not flags.lengths:p.error('provide --lengths or --verify')
    try:answer=verify() if flags.verify else solve(flags.lengths,flags.weights,flags.lost)
    except ValueError as e:p.error(str(e))
    print(json.dumps(answer,indent=2))
