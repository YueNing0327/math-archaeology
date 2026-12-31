"""Fixed single-cell readings on integral tables, testing only realizable moves."""
from pathlib import Path
import sys,json,argparse
from functools import lru_cache
from itertools import combinations
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from round27.transport.transport import feasible

def require(ok):
    if not ok:raise ValueError("invalid table specification")

def cycles(n,m,edges):
    adj=[[] for _ in range(n+m)]
    for i,j in edges:
        adj[i].append(n+j)
        adj[n+j].append(i)
    def walk(start,path,seen):
        u=path[-1]
        for v in adj[u]:
            if v==start and len(path)>=4 and path[1]<u:
                yield [(min(a,b),max(a,b)-n) for a,b in zip(path,path[1:]+[start])]
            elif v>start and v not in seen:
                yield from walk(start,path+[v],seen|{v})
    for i in range(n):
        if len(adj[i])>=2:yield from walk(i,[i],{i})

def solve(doc):
    if type(doc)==dict and 'answers' in doc:
        spec=doc.copy()
        answers=spec.pop('answers')
        plan=solve(spec)
        require(plan['status']=='ok' and type(answers)==list and len(answers)==len(plan['read']))
        require(all(x is None or type(x)==int for x in answers))
        require(answers.count(None)<=spec.get('missing',0))
        rows,cols=spec['rows'],spec['cols']
        data=list(zip(plan['read'],answers))
        valid=[k for k,(_,v) in enumerate(data) if v is not None]
        for omit in combinations(valid,min(spec.get('errors',0),len(valid))):
            l=[r[:] for r in spec.get('lo',[[0]*len(cols) for _ in rows])]
            h=[r[:] for r in spec.get('hi',[[min(x,y) for y in cols] for x in rows])]
            for k in valid:
                if k not in omit:
                    (i,j),v=data[k]
                    if not l[i][j]<=v<=h[i][j]:break
                    l[i][j]=h[i][j]=v
            else:
                a=feasible(rows,cols,l,h)
                if a is None:continue
                if 'target' in spec:
                    plan['value']=sum(x*y for r,t in zip(a,spec['target']) for x,y in zip(r,t))
                else:
                    plan['table']=a
                    plan['repairs']=[[i,j,v,a[i][j]] for (i,j),v in data if a[i][j]!=v]
                return plan
        return dict(status='inconsistent')
    require(type(doc)==dict and {'rows','cols'}<=doc.keys()<=set('rows cols lo hi costs target errors missing'.split()))
    rows,cols=doc['rows'],doc['cols']
    for x in (rows,cols):
        require(type(x)==list and len(x)>0 and all(type(z)==int and z>=0 for z in x))
    n,m=len(rows),len(cols)
    def matrix(name,default,check):
        a=doc.get(name,default)
        require(type(a)==list and len(a)==n)
        for row in a:
            require(type(row)==list and len(row)==m and all(check(x) for x in row))
        return a
    natural=lambda z:type(z)==int and z>=0
    errors,missing=doc.get('errors',0),doc.get('missing',0)
    require(natural(errors) and natural(missing))
    demand=2*errors+missing+1
    low=matrix('lo',[[0]*m for _ in rows],natural)
    high=matrix('hi',[[min(x,y) for y in cols] for x in rows],natural)
    costs=matrix('costs',[[1]*m for _ in rows],lambda z:z is None or natural(z))
    target=matrix('target',None,lambda z:type(z)==int) if 'target' in doc else None
    edges=[(i,j) for i in range(n) for j in range(m) if low[i][j]<high[i][j]]
    if sum(rows)!=sum(cols) or any(a>b for u,v in zip(low,high) for a,b in zip(u,v)) or feasible(rows,cols,low,high) is None:
        return {'status':'infeasible'}
    hits={}
    total=real=0
    for loop in cycles(n,m,edges):
        total+=1
        l=[r[:] for r in low]
        h=[r[:] for r in high]
        for t,(i,j) in enumerate(loop):
            if t%2:l[i][j]+=1
            else:h[i][j]-=1
        before=feasible(rows,cols,l,h)
        if before is None:continue
        real+=1
        if target is not None and not sum((-1)**t*target[i][j] for t,(i,j) in enumerate(loop)):continue
        after=[r[:] for r in before]
        for t,(i,j) in enumerate(loop):after[i][j]+=(-1)**t
        key=frozenset((i,j) for i,j in loop if costs[i][j] is not None)
        if len(key)<demand:return dict(status='indistinguishable',pair=[before,after],distance=len(key),required=demand)
        hits[key]=[before,after]
    keys=[]
    for k in sorted(hits,key=lambda z:(len(z),sorted(z))):
        if not any(a<=k for a in keys):keys.append(k)
    @lru_cache(None)
    def best(remaining):
        if not remaining:return 0,0,()
        cells,d=remaining[0]
        options=[]
        for pick in combinations(sorted(cells),d):
            todo=[]
            for k,r in remaining[1:]:
                need=r-len(k.intersection(pick))
                if need>0:todo.append((k.difference(pick),need))
            cost,num,tail=best(tuple(todo))
            options.append((cost+sum(costs[i][j] for i,j in pick),num+d,tuple(sorted(tail+pick))))
        return min(options)
    price,num,chosen=best(tuple((k,demand) for k in keys))
    witnesses=[]
    for e in chosen:
        k=next(k for k in keys if e in k and len(k.intersection(chosen))==demand)
        witnesses.append(dict(omit=list(e),pair=hits[k]))
    return dict(status='ok',cost=price,read=list(map(list,chosen)),cycles=total,
                required=demand,realizable=real,constraints=len(keys),witnesses=witnesses)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('file',type=Path)
    print(json.dumps(solve(json.loads(p.parse_args().file.read_text('utf-8-sig'))),indent=1))

