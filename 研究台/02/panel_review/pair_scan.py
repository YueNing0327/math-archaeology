"""Cost frontier tests, including ties and empty inputs. One scalar visible coordinate."""
from itertools import product
from collections import Counter,defaultdict
from pathlib import Path
from fractions import Fraction as F
import json,sys,random
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'realize'))
from realize import solve

def need(ok,*v):
    if not ok:raise ValueError(v)

def table(words,X):
    m=len(next(iter(X.values())))
    d={'':(1,)+(0,)*(m-1)}
    trans={a:tuple(zip(*A)) for a,A in X.items()}
    for w in words:
        d[w]=tuple(sum(x*y for x,y in zip(d[w[:-1]],col) if x and y) for col in trans[w[-1]])
    return tuple(d[w][0] for w in words)

def exact(X):
    return {a:[[F(e) for e in r] for r in A] for a,A in X.items()}

def compare(case):
    costs,h,models=case
    maxprice=(2*h+1)*max(costs.values())
    cost={'':0}
    queue=['']
    for u in queue:
        for a,c in costs.items():
            if cost[u]+c<=maxprice:
                cost[u+a]=cost[u]+c;queue.append(u+a)
    words=sorted(queue[1:],key=lambda w:(cost[w],w))
    x=sorted({table(words,model) for model in models})
    events=Counter(systems=len(models),output_classes=len(x),words_evaluated=len(words)*len(models))
    for N in range(maxprice):
        k=sum(cost[w]<=N for w in words)
        groups=defaultdict(list)
        for z in x: groups[z[:k]].append(z)
        for prefix,vals in groups.items():
            if len(vals)<2:continue
            # Pair first-disagreement costs are exactly the union over
            # adjacent pairs when complete outputs are sorted lexicographically.
            times={cost[words[next(i for i,(u,v) in enumerate(zip(a,b)) if u!=v)]] for a,b in zip(vals,vals[1:])}
            d=dict(costs=costs,visible=1,cap=h,limit=N,returns={w:[[v]] for w,v in zip(words,prefix)})
            report=solve(d,pair=True)
            E=report['worst_case_prefix']
            need(report['next_difference']<=min(times)<=max(times)<=E,d,times,E)
            need(E==report['observe']+report['reach']+(1+2*(h-report['hidden_rank']))*max(costs.values()),d,E)
            p=report['pair_witness'];a,b=[exact(p[k]) for k in ('base','challenger')]
            trial=words[:sum(cost[w]<=E for w in words)]
            A,B=table(trial,a),table(trial,b)
            ind=next(i for i,(u,v) in enumerate(zip(A,B)) if u!=v)
            need(A[:k]==B[:k]==prefix and E==cost[trial[ind]] and p['first_difference']==E,d,E)
            events.update(prefixes=1,all_pairs=len(vals)*(len(vals)-1)//2,
                          sharp_on_binary_family=int(max(times)==E),
                          both_witnesses_replayed=1,slack=int(h>report['hidden_rank']))
    return dict(events)

def matrices(abc,n):
    def unroll(a):
        return {c:[a[j:j+n] for j in range(i*n*n,(i+1)*n*n,n)] for i,c in enumerate(abc)}
    size=len(abc)*n*n
    if size<12:return [unroll(bits) for bits in product([0,1],repeat=size)]
    # Enumerate a specified 8-bit subfamily, rather than all 2^18 two-mode 3-state systems.
    return [unroll([0,x[0],0,0,x[1],x[2],x[3],0,0,0,0,x[4],x[5],0,x[6],0,x[7],0])
            for x in product([0,1],repeat=8)]

def run():
    result=[]
    for (prices,h) in [([1,1],1),([1,2],1),([2,3],1),([2,4],1),([1],2),([1,2],2)]:
        c=dict(zip('AB',prices))
        out=compare((c,h,matrices(c,h+1)))
        result.append(dict(costs=c,cap=h,**out))
    return result
if __name__=='__main__':print(json.dumps(run(),indent=2))
