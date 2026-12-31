"""Choose one two-ended reading per directed desk pair; charge shared files once."""
import argparse, json
from pathlib import Path
from collections import defaultdict
ROOT=Path(__file__).resolve().parent

def solve(doc):
    costs=doc['bytes']
    if not costs or any(type(c)!=int or c<=0 for c in costs.values()):raise ValueError('positive integral costs needed')
    uses=defaultdict(set); colors=defaultdict(set)
    for label,a,b in doc['edges']:
        if a not in costs or b not in costs or a==b or not label:raise ValueError('bad route')
        colors[label].add((a,b))
        for k in (a,b):uses[k].add(label)
    cross=sorted(k for k,T in uses.items() if len(T)>1)
    if len(cross)>23:raise ValueError('more than 23 shared files; subdivide the input')
    # Forget a shared component as soon as the last label using it is processed.
    # Each state carries minimum (cost, list of distinct paths) at that coverage.
    bits={x:1<<j for j,x in enumerate(cross)}
    masks={g:{x for e in colors[g] for x in e if x in bits} for g in colors}
    order=[];seen=set()
    while masks:
        def rank(g):
            later=set().union(*(s for k,s in masks.items() if k!=g))
            return len((seen|masks[g])&later),len(masks[g]-seen),g
        label=min(masks,key=rank)
        order.append(label)
        seen.update(masks.pop(label))
    dp={(0,0):(0,())}
    counts=[1]
    for label in order:
        nextdp={}
        for k in cross:uses[k].discard(label)
        live=sum(bits[k] for k in cross if uses[k])
        options={}
        for a,b in sorted(colors[label]):
            ma,mb=bits.get(a,0),bits.get(b,0)
            code=ma|mb
            # Same subset of shared files => buy only the cheapest private endpoints.
            cost=costs[a]+costs[b]
            candidate=(cost,a,b,ma,mb)
            if code not in options or candidate<options[code]:options[code]=candidate
        for (num,paid),(price,witness) in dp.items():
            k=(num,paid&live)
            if k not in nextdp or (price,witness)<nextdp[k]:nextdp[k]=(price,witness)
            for cost,a,b,ma,mb in options.values():
                x=price+cost-(costs[a] if ma&paid else 0)-(costs[b] if mb&paid else 0)
                k=(num+1,(paid|ma|mb)&live)
                if k not in nextdp or x<=nextdp[k][0]:
                    trial=(x,witness+((label,a,b),))
                    if k not in nextdp or trial<nextdp[k]:nextdp[k]=trial
        dp=nextdp;counts.append(len(dp))
    report=[]
    for (num,key),(price,paths) in sorted(dp.items()):
        files=sorted({x for t in paths for x in t[1:]})
        if key!=0 or sum(costs[f] for f in files)!=price or len({t[0] for t in paths})!=num:
            raise ValueError('invalid witness')
        report.append(dict(pairs=num,bytes=price,files=files,paths=paths))
    return dict(shared=cross,states=counts,frontier=report)

def compare(doc,limit):
    import sys
    sys.path.insert(0,str(ROOT))
    import cover
    # The original one-item model has no discounts across different packages.
    d={'budget':limit,'items':[dict(id=a+' <- '+b,cost=doc['bytes'][a]+doc['bytes'][b],tags=[label]) for label,a,b in doc['edges']]}
    return cover.solve(d)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('data',type=Path,nargs='?',default=ROOT/'edges.json')
    ap.add_argument('--budget',type=int)
    ap.add_argument('--compare',action='store_true')
    a=ap.parse_args()
    doc=json.loads(a.data.read_bytes());out=solve(doc)
    if a.budget is not None:
        if a.budget<=0:ap.error('positive budget required')
        out={'best':max((v for v in out['frontier'] if v['bytes']<=a.budget),key=lambda v:v['pairs'])}
        if a.compare:out['independent']=compare(doc,a.budget)
    print(json.dumps(out,ensure_ascii=False,indent=2))
