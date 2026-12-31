"""Budgeted distinct-tag coverage with lower/upper bounds. Python 3.10+."""
import argparse,heapq,json,sys
from fractions import Fraction
from pathlib import Path


def _parse(doc):
    budget,items=doc['budget'],doc['items']
    if type(budget)!=int or budget<=0 or not isinstance(items,list):
        raise ValueError('positive integer budget and items array required')
    ids,cheapest=set(),{}
    for item in items:
        name,cost,raw=item['id'],item['cost'],item['tags']
        if not isinstance(name,str) or not name or name in ids:
            raise ValueError('unique nonempty string id required')
        ids.add(name)
        if type(cost)!=int or cost<=0:
            raise ValueError('cost must be a positive integer')
        if not isinstance(raw,list) or not all(isinstance(t,str) and t for t in raw):
            raise ValueError('tags must be a list of nonempty strings')
        tags=frozenset(raw)
        if tags and cost<=budget and (tags not in cheapest or (cost,name)<cheapest[tags]):
            cheapest[tags]=cost,name
    return budget,{name:(cost,tags) for tags,(cost,name) in cheapest.items()}


def _greedy(pool,budget,seed=None):
    def priority(name,gain):
        return -Fraction(gain,pool[name][0]),-gain,name
    selected,seen=[],set()
    if seed is not None:
        selected.append(seed)
        budget-=pool[seed][0]
        seen.update(pool[seed][1])
    heap=[priority(i,len(t)) for i,(_,t) in pool.items()]
    heapq.heapify(heap)
    while heap and budget:
        _,neg,i=heapq.heappop(heap)
        c,t=pool[i]
        if c>budget:continue
        gain=len(t-seen)
        if not gain:continue
        if gain!=-neg:
            heapq.heappush(heap,priority(i,gain))
        else:
            selected.append(i)
            seen.update(t)
            budget-=c
    return selected


def _cap(pool,names,budget,known):
    # Finite union bound, then fractional knapsack on the residual gains.
    distinct=set()
    gains=[]
    for i in names:
        c,t=pool[i]
        if c<=budget:
            extra=t-known
            if extra:
                distinct.update(extra)
                gains.append((Fraction(len(extra),c),c))
    credit=0
    for ratio,c in sorted(gains,reverse=True):
        credit+=int(ratio*min(c,budget))
        budget-=c
        if budget<=0:break
    return len(known)+min(len(distinct),credit)


def solve(doc):
    budget,pool=_parse(doc)
    def describe(seq):
        tags=set()
        for i in seq:tags.update(pool[i][1])
        return dict(selected=list(seq),cost=sum(pool[i][0] for i in seq),
                    coverage=len(tags),tags=sorted(tags))

    greedy=describe(_greedy(pool,budget))
    best=greedy
    upper=_cap(pool,pool,budget,set())
    initial_upper=upper
    for seed in sorted(pool,key=lambda i:(-len(pool[i][1]),pool[i][0],i))[:8]:
        if best['coverage']==upper:break
        proposal=describe(_greedy(pool,budget,seed))
        if (proposal['coverage'],-proposal['cost'])>(best['coverage'],-best['cost']):
            best=proposal
    nodes=0

    def search(names,remaining,known,chosen):
        nonlocal nodes,best
        nodes+=1
        if len(known)>best['coverage']:best=describe(chosen)
        if not names or not remaining:return len(known)
        cap=_cap(pool,names,remaining,known)
        if cap<=best['coverage'] or nodes>=15000:return cap
        i,*tail=names
        c,t=pool[i]
        include=0
        if c<=remaining and not t<=known:
            include=search(tail,remaining-c,known|t,chosen+[i])
        if best['coverage']>=cap:return cap
        return max(include,search(tail,remaining,known,chosen))

    if best['coverage']<upper and len(pool)<=48:
        names=sorted(pool,key=lambda i:(-Fraction(len(pool[i][1]),pool[i][0]),i))
        upper=search(names,budget,set(),[])
    return dict(**best,budget=budget,greedy=greedy,initial_upper=initial_upper,
                upper_bound=upper,gap=upper-best['coverage'],optimal=upper==best['coverage'],
                candidates=len(pool),nodes=nodes)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input',help='JSON file or - for stdin')
    arg=ap.parse_args().input
    try:
        doc=json.load(sys.stdin) if arg=='-' else json.loads(Path(arg).read_text(encoding='utf-8-sig'))
        print(json.dumps(solve(doc),indent=2,ensure_ascii=False))
    except (ValueError,KeyError,TypeError,OSError) as e:
        sys.exit('error: '+str(e))
