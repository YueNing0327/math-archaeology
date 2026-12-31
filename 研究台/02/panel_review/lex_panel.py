"""Order-sensitive panel variant: choose columns in actual suffix order.

This reference implementation directly scans the truncated rectangles. It
does not change the underlying realization or the default panel program.
"""
import json,sys,argparse
from pathlib import Path
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'realize'))
from realize import parse,solve,first_returns,rational,require,serialize,forecast,_unique_object
from panel import construct,recover

def ordered(answer,doc):
    b,h,c,spent,N,z,_,_=parse(doc)
    u=first_returns(z)
    right=[]
    for price in sorted({t for t in spent.values() if t+min(c.values())<=N}):
        starts=[x for x in u if spent[x]+price<=N]
        old={}
        def fresh(y,j):
            v=[u[x+y][i][j] for x in starts for i in range(b)]
            for l,row in old.items():
                if v[l]:
                    alpha=v[l]
                    v=[x-alpha*a for x,a in zip(v,row)]
            k=next((i for i,x in enumerate(v) if x),None)
            if k is None:return False
            old[k]=[x/v[k] for x in v]
            return True
        for t in right:fresh(t['word'],t['index'])
        for y in sorted(y for y in u if spent[y]==price):
            for j in range(b):
                if fresh(y,j):right.append(dict(word=y,index=j,cost=price))
    family={(x['word'],x['index']) for x in right}
    require(len(right)==answer['hidden_rank'],'unexpected dual rank')
    require(all(len(w)==1 or (w[1:],k) in family for w,k in family),'not suffix closed')
    return dict(answer,certificate=dict(answer['certificate'],right=right))

def lex_panel(doc,values=None,minimum=False):
    require('parameters' not in doc,'supply a prefix only')
    ans=solve(doc)
    require(ans['status']!='inconsistent','inconsistent prefix')
    require(minimum or ans['hidden_rank']==ans['cap'],'require cap equal to minimum, or explicitly pass --minimum')
    ans=ordered(ans,doc)
    b=ans['visible']
    plan=construct(ans)
    probes=[dict(cost=c,word=w,row=i,column=j) for c,w,i,j,_,_ in plan]
    out=dict(assumed_hidden_rank=ans['hidden_rank'],count=len(probes),
        sum_of_query_costs=sum(p['cost'] for p in probes),probes=probes)
    if values is not None:
        require(type(values)==list and len(values)<=len(plan),'need a prefix of answers')
        _,model=recover(ans,plan,[rational(t) for t in values])
        used=len(values)
        frontier=plan[used][:4] if used<len(plan) else None
        fixed=[]
        for w in doc.get('predict',[]):
            c=sum(ans['costs'][a] for a in w)
            known=[[frontier is None or (c,w,i,j)<frontier for j in range(b)] for i in range(b)]
            raw=forecast(model,b,w)['all_returns']
            fixed.append(dict(word=w,values=[[v if ok else None for v,ok in zip(r,m)] for r,m in zip(raw,known)]))
        out.update(next=probes[used] if frontier else None,determined=fixed,completion=serialize(model))
    return out

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('doc',type=Path)
    ap.add_argument('--answers',nargs='*')
    ap.add_argument('--minimum',action='store_true')
    args=ap.parse_args()
    try:
        obj=json.loads(args.doc.read_text(encoding='utf-8-sig'),object_pairs_hook=_unique_object)
        print(json.dumps(lex_panel(obj,args.answers,args.minimum),indent=2))
    except (ValueError,OSError) as err:ap.error(str(err))
