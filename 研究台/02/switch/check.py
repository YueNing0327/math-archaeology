"""Independent small finite checks: raw input words, never polynomial basis propagation."""
from collections import Counter,defaultdict
from fractions import Fraction as Q
import itertools,sys,json,random
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE),str(HERE.parent/'realize'),str(HERE.parent/'switch_review')]
import observe,factory,ticket_factory,calendar_plan,switches,realize
from round30.equal import returnmap
from round7.chain import chain

def require(t,note):
    if not t:raise ArithmeticError(note)

def exact(A):return tuple(tuple(Q(x) for x in r) for r in A)
def unit(n):return exact([[int(i==j) for j in range(n)] for i in range(n)])
def times(A,B):
    return tuple(tuple(sum((x*y for x,y in zip(r,v) if x and y),Q(0)) for v in zip(*B)) for r in A)
def plus(A,B,e=-1):
    return tuple(tuple(x+e*y for x,y in zip(r,v)) for r,v in zip(A,B))
def setup(doc):
    M={a:exact(A) for a,A in doc['matrices'].items()};n=len(next(iter(M.values())))
    if 'groups' in doc:
        g=doc['groups'];b=len(set(g))
        L=exact([[Q(int(y==j),g.count(j)) for y in g] for j in range(b)])
        R=exact([[int(j==y) for j in range(b)] for y in g])
    elif 'visible' in doc:
        L=unit(n)[:doc['visible']];R=tuple(zip(*L))
    else:L=exact(doc['lift']);R=exact(doc['read'])
    return M,L,R

def raw(doc,t):
    M,L,R=setup(doc);b=len(L);I=unit(b)
    SM={k:times(times(L,u),R) for k,u in M.items()}
    total={'':I};pred={'':I};first={};res={}
    step={'':L}
    for n in range(1,t+1):
        step={w+a:times(r,m) for w,r in step.items() for a,m in M.items()}
        for word,T in step.items():
            v=times(T,R);total[word]=v
            pred[word]=times(pred[word[:-1]],SM[word[-1]])
            res[word]=plus(v,pred[word])
            x=v
            for j in range(1,n):x=plus(x,times(first[word[:j]],total[word[j:]]))
            first[word]=x
    return total,first,res

def diff(U):return any(any(row) for row in U)

def tensors(letters,res):
    w=next((w for w,M in res.items() if diff(M)),None)
    if w is None:return None,[]
    out=[];n=len(w);b=len(res[w])
    for i in range(b):
        for j in range(b):
            rows={a:T[i][j] for a,T in res.items() if len(a)==n and T[i][j]}
            if rows:out.append((i,j,rows))
    return n,out

def cutsums(T,mask):
    res=Counter()
    for w,a in T.items():
        seg=[];k=0
        for i in range(len(w)):
            if (mask>>i)&1 or i==len(w)-1:
                seg.append(''.join(sorted(w[k:i+1])));k=i+1
        res[tuple(seg)]+=a
    return {k:v for k,v in res.items() if v}

def tickets(m,D):
    if m==1:yield (D,);return
    for i in range(1,D-m+2):
        for t in tickets(m-1,D-i):yield (i,)+t

def detect(T,letters,cuts,D=None):
    sums=cutsums(T,cuts)
    if not sums or D is None:return bool(sums)
    grid=[dict(zip(letters,z)) for z in tickets(len(letters),D)]
    for params in itertools.product(grid,repeat=cuts.bit_count()+1):
        z=0
        for runs,k in sums.items():
            f=k
            for r,y in zip(runs,params):
                for char in r:f*=y[char]
            z+=f
        if z:return True
    return False

def raw_schedule(doc,witness):
    M,L,R=setup(doc)
    X=L;Y=unit(len(L))
    for seg in witness['schedule']:
        alpha={a:Q(x) for a,x in seg['weights'].items()}
        require(sum(alpha.values())==1 and min(alpha.values())>0,'not strictly positive')
        K=exact([[sum(alpha[s]*M[s][i][j] for s in M) for j in range(len(R))] for i in range(len(R))])
        C=times(times(L,K),R)
        for _ in range(seg['steps']):X=times(X,K);Y=times(Y,C)
    require(times(X,R)==exact(witness['truth']) and Y==exact(witness['compressed']) and Y!=times(X,R),'schedule replay')

def check_model(doc,D=None,cross=False):
    M,L,R=setup(doc);h=len(R)-len(L)
    z=observe.analyze(doc,tickets=D)
    T,U,F=raw(doc,h+1)
    l,C=tensors(list(M),F)
    require(z['exact']==(l==None),'exact')
    score=z['certificate']
    def recover(w):
        if w not in T:
            p=L
            for a in w:p=times(p,M[a])
            T[w]=times(p,R)
        if w not in U:
            x=T[w]
            for i in range(1,len(w)):
                recover(w[:i]);recover(w[i:])
                x=plus(x,times(U[w[:i]],T[w[i:]]))
            U[w]=x
    for i,(x,a) in enumerate(score['prefix']):
        for j,(y,b) in enumerate(score['suffix']):
            recover(x+y)
            require(U[x+y][a][b]==Q(score['minor'][i][j]),'Hankel witness')
    model={'matrices':z['realization'],'visible':len(L)}
    require(all(T[w]==v for w,v in raw(model,h+1)[0].items()),'reduced realization')
    if l:
        need=z['fastest']
        require(need['length']==l and F[need['word']][need['entry'][0]][need['entry'][1]]==Q(need['gap']),'first defect')
        feasible=[]
        for i,j,tbl in C:
            found=[k.bit_count() for k in range(1<<(l-1)) if detect(tbl,list(M),k,D)]
            if cross:
                arg=dict(alphabet=''.join(M),coefficients={w:str(v) for w,v in tbl.items()})
                if D:arg['tickets']=D
                other=switches.solve(arg)
                v=other.get('ticketed',other)
                require((min(found) if found else None)==v.get('cuts'),'switch Review')
                if (i,j)==tuple(need['entry']):require(need['ranks']==other['ranks'],'flattening ranks')
            feasible.extend(found)
        require(z['changes_at_fastest']==min(feasible,default=None),'first change min')
        for row in z['by_budget']:
            if row['shortest']:raw_schedule(doc,row['shortest'])
    return z

def trials():
    data=Counter()
    for t in itertools.product(range(2),repeat=8):
        d={'visible':1,'matrices':{a:[list(t[i:i+2]),list(t[i+2:i+4])] for a,i in [('A',0),('B',4)]}}
        z=check_model(d,cross=True)
        data['binary_two_state']+=1;data['binary_exact']+=z['exact']
    rng=random.Random(9591)
    for i in range(125):
        letters='AB' if i%4 else 'ABC';h=1+i%3;b=1+(i%2);n=b+h
        doc={'visible':b,'matrices':{a:[[rng.randint(-1,1) for _ in range(n)] for _ in range(n)] for a in letters}}
        if i%3==0:doc.pop('visible');doc['groups']=[x%b for x in range(n)]
        if i%5==0:
            doc.pop('visible',None);doc.pop('groups',None)
            doc['lift']=[[int(i==j) for j in range(n)] for i in range(b)]
            doc['read']=[[int(i==j) if i<b else rng.randint(-1,1) for j in range(b)] for i in range(n)]
        for extra in [None,0,1,2]:
            check_model(doc,None if extra is None else len(letters)+extra,cross=True)
            data['signed_grid_and_continuous']+=1
    return data

def calendars():
    out={};conditions=checks=lower=0
    for h in range(1,9):
        for m in (1,2,3,4):
            f=calendar_plan.hard_sets(h,m)
            limits=set()
            # Derive admissibility from contiguous splits without the incremental cost formula.
            for z in range(1<<h):
                order=max(2,z.bit_length()+1)
                separators=[0]+[i for i in range(1,order) if not (z>>(i-1))&1]+[order]
                blocks=[b-a for a,b in zip(separators,separators[1:])]
                dim=sum(2**x-1 for x in blocks)-1
                if dim<=h and max(blocks)<=m:
                    limits.add(z)
                    require(f[z]==dim,'dimension')
                    if h<=6 and m<=3:
                        x=factory.system([blocks],hidden=h,letters=m)
                        t=observe.analyze(x,front_only=True)
                        require(t['checks']['all_positive'] and t['checks']['all_doubly_stochastic'] and t['effective_hidden']==dim,'lower positive')
                        if order<=5:
                            # Tensor of the product of alternating factors, checked via pure-word readings.
                            _,cs=tensors(None,raw(x,order)[2])
                            for w in range(1<<(order-1)):
                                require(detect(cs[0][2],list(x['matrices']),w)==(w&z==z),'calendar witness')
                                lower+=1
                conditions+=1
            require(limits==set(f),'calendar family')
            for k in range(h+1):
                ans=calendar_plan.plan(h,m,k)
                options=[{z for z in limits if z&x==z} for x in range(1<<max(0,h-1)) if x.bit_count()<=k]
                reachable={frozenset()}
                top=None
                for count in range(1,len(limits)+1):
                    reachable={p|q for p in reachable for q in options}
                    if limits in reachable:top=count;break
                    if any(z.bit_count()>k for z in limits):break
                require(ans.get('count')==top,'optimal number')
                checks+=1
            out[f'{h}:{m}']=calendar_plan.plan(h,m,0 if m==1 else (h+1)//3)['count']
    return dict(budget_checks=checks,patterns=conditions,physical_checks=lower,counts=out)

def old_and_new():
    cases=0
    for t in (1,2,3):
        for b in (1,2):
            n=t+b;M=[[int(i+1==j) or (i+j)%2 for j in range(n)] for i in range(n)]
            doc={'visible':b,'matrices':{'A':M}}
            z=observe.analyze(doc);arg=observe.measure(doc,2*t+1)
            r=realize.solve(arg)
            old=returnmap.solve(dict(cap=t,returns=list(arg['returns'].values())))
            require(r['status']==old['status']=='unique' and r['min_prefix']==old['min_prefix'] and
               r['hidden_rank']==old['hidden_rank']==z['effective_hidden'],'M245')
            A=[u[b:] for u in M[b:]];C=[u[b:] for u in M[:b]]
            q=chain.analyze(dict(A=list(map(list,zip(*A))),C=C))
            require(q['rank']==z['certificate']['reachable'],'M45')
            cases+=1
    x=json.loads((HERE/'mixed.json').read_bytes())
    expected=realize.solve(observe.measure(x,5))
    z=check_model(x,cross=True)
    require(expected['status']=='unique' and expected['hidden_rank']==z['effective_hidden']==2 and expected['min_prefix']==3,'realization')
    return dict(single_mode=cases,hidden=2,mixed_identified_after=expected['min_prefix'])

def sharp():
    trials=[]
    for m in range(1,6):
        for q in range(5):
            for h in (1,2,5,7):
                desc=ticket_factory.description(h,m,m+q)
                x=ticket_factory.example(h,m,m+q)
                z=observe.analyze(x,tickets=m+q)
                require(z['effective_hidden']==desc['effective_hidden'] and z['least_changes']==z['changes_at_fastest']==desc['max_changes'],'ticket sharp')
                require(all(z['checks'].values()),'not strictly positive doubly stochastic')
                trials.append([m,q,h,z['least_changes']])
    for h in (10,13):
        model=ticket_factory.example(h,3,6)
        z=observe.analyze(model,tickets=6)
        require(z['changes_at_fastest']==(3*h+2)//8,'six-ticket bridge')
        trials.append([3,3,h,z['changes_at_fastest']])
    for m in (2,3,4):
        for l in range(2,8):
            for k in range(l-len(range(0,l,m))+1):
                if observe.cost_floor(l,k)>11:continue
                x=factory.system([factory.layout(l,k)])
                z=observe.analyze(x)
                require(z['least_changes']==k and z['effective_hidden']==observe.cost_floor(l,k)
                        and z['fastest']['length']==l,'degree formula')
    for plans,curve in [([[2],[1,1,1]],[3,2]),([[2,2],[2,1,1,1],[1,1,1,1,1,1]],[6,5,4])]:
        doc=factory.system(plans)
        z=observe.analyze(doc)
        require([t['shortest']['length'] for t in z['by_budget']]==curve,'tradeoff')
        # Separate brute-force polynomial grouping at each length.
        for n in range(2,curve[0]+1):
            _,_,F=raw(doc,n)
            u={w:A[0][0] for w,A in F.items() if len(w)==n}
            for c,v in enumerate(curve):
                if n<=v:require(any(detect(u,'AB',q) for q in range(1<<(n-1)) if q.bit_count()<=c)==(n==v),'tradeoff direct')
    return dict(ticketed=len(trials),curves=[[3,2],[6,5,4]],tested=trials)

if __name__=='__main__':
    print(json.dumps(dict(direct=trials(),plans=calendars(),independent=old_and_new(),sharp=sharp()),indent=2))
