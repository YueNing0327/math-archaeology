"""Exact certificates, adaptive questions and fixed readings for binary tables."""
from __future__ import annotations
from collections import deque
from functools import lru_cache
from itertools import combinations
import argparse,json
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from uniform import fixed as fixed_regular

class Limit(RuntimeError):
    """Incomplete attempts do not count as optima."""

def check(b,msg):
    if not b:raise ValueError(msg)

def natural(z):
    return type(z)==int and z>=0

def validate(d):
    check(type(d) is dict and 'table' in d and set(d)<={'table','cost','locked'},'expected table, optional cost and locked')
    a=d['table']
    check(type(a) is list and a and all(type(r) is str and r and set(r)<=set('01') for r in a),'binary string rows needed')
    m,n=len(a),len(a[0])
    check(m+n<=80 and all(len(r)==n for r in a),'rectangular, at most 80 rows plus columns')
    c=d.get('cost',[[1]*n for _ in a])
    check(type(c) is list and len(c)==m and all(type(r) is list and len(r)==n and all(map(natural,r)) for r in c),'cost: nonnegative integer grid')
    locks=d.get('locked',[])
    check(type(locks) is list and all(type(p) is list and len(p)==2 and all(map(natural,p)) and p[0]<m and p[1]<n for p in locks),'locked: list of zero-based [row,col]')
    return a,c,frozenset(map(tuple,locks))

def coords(m,n):
    return [(i,j) for i in range(m) for j in range(n)]

def margins(a):
    return [row.count('1') for row in a],[col.count('1') for col in zip(*a)]

def flipped(a,E):
    E=set(E)
    return [''.join(str(int(b)^int((i,j) in E)) for j,b in enumerate(row)) for i,row in enumerate(a)]

def network(a,L):
    m,n=len(a),len(a[0])
    G=[{} for _ in range(m+n)]
    for i,j in coords(m,n):
        if (i,j) in L:continue
        t,h=(i,m+j) if a[i][j]=='0' else (m+j,i)
        G[t][h]=(i,j)
    return G

def shortest(a,L):
    """Per-cell minimum edit counts, plus a common minimum-cost-in-Hamming witness."""
    m,n=len(a),len(a[0]);G=network(a,L)
    W=[[None]*n for _ in range(m)]
    best=None
    for h in range(len(G)):
        q=deque([h]);path={h:[]}
        while q:
            v=q.popleft()
            if h in G[v]:
                i,j=G[v][h]
                ring=[(i,j)]+path[v]
                W[i][j]=len(ring)
                if best is None or len(ring)<len(best):best=ring
            for y,e in G[v].items():
                if y not in path:path[y]=path[v]+[e];q.append(y)
    other=flipped(a,best) if best else None
    if best:check(margins(a)==margins(other) and a!=other and not L.intersection(best),'bad ring')
    return dict(unique=not best,edit_counts=W,shortest=best,alternative=other)

def certificate(a,c,L,max_component=19):
    """Order DP inside each SCC. An edge is queried iff it points backwards."""
    m=len(a);G=network(a,L);n=len(G)
    reach=[]
    for u in range(n):
        seen={u};todo=[u]
        while todo:
            for v in G[todo.pop()]:
                if v not in seen:seen.add(v);todo.append(v)
        reach.append(seen)
    active=set(range(n));order=[];states=0
    # Forward SCC order by reverse reach-set size (strictly drops along component arcs).
    for u in sorted(active,key=lambda v:-len(reach[v])):
        if u not in active:continue
        C=sorted(v for v in reach[u] if u in reach[v])
        active.difference_update(C)
        k=len(C)
        if k==1:order+=C;continue
        if k>max_component:raise Limit('SCC limit')
        pos={v:i for i,v in enumerate(C)}
        out=[[(1<<pos[v],c[i][j]) for v,(i,j) in G[w].items() if v in pos] for w in C]
        @lru_cache(None)
        def price(mask):
            if not mask:return 0,0,0
            best=None
            x=mask
            while x:
                b=x&-x;i=b.bit_length()-1
                p,q,_=price(mask^b)
                for flag,t in out[i]:
                    if mask&flag:p+=t;q+=1
                cand=p,q,i
                if best is None or cand<best:best=cand
                x^=b
            return best
        suffix=[];mask=(1<<k)-1
        while mask:
            _,_,i=price(mask);suffix.append(C[i]);mask^=1<<i
        states+=price.cache_info().currsize
        price.cache_clear()
        order+=reversed(suffix)
    idx={v:i for i,v in enumerate(order)}
    read=sorted(e for i,edges in enumerate(G) for j,e in edges.items() if idx[i]>idx[j])
    y=flipped(a,read)
    check(shortest(y,L)['unique'] and shortest(a,L|set(read))['unique'],'bad signature')
    return dict(cost=sum(c[i][j] for i,j in read),read=read,order=[('r'+str(x) if x<m else 'c'+str(x-m)) for x in order],
                nearest_unique_for_its_own_margins=y,states=states)

def options(a,L,limit=350):
    """All binary completions, using exact row and remaining-column capacities."""
    m,n=len(a),len(a[0]); R,C=margins(a)
    def compatible(i,j,b):
        return (i,j) not in L or int(a[i][j])==b
    below0=[[0]*n for _ in range(m+1)];below1=[[0]*n for _ in range(m+1)]
    for i in reversed(range(m)):
        for j in range(n):
            below0[i][j]=below0[i+1][j]+int(not compatible(i,j,0))
            below1[i][j]=below1[i+1][j]+int(compatible(i,j,1))
    result=[]; steps=0
    def visit(i,C,prefix):
        nonlocal steps
        if len(result)>=limit:raise Limit('too many completions')
        if i==m:
            result.append(tuple(prefix));return
        fixed=[];free=[]
        for j,x in enumerate(C):
            zero=compatible(i,j,0) and below0[i+1][j]<=x<=below1[i+1][j]
            one=compatible(i,j,1) and below0[i+1][j]<x<=below1[i+1][j]+1
            if zero:
                if one:free.append(j)
            elif one:fixed.append(j)
            else:return
        need=R[i]-len(fixed)
        if not 0<=need<=len(free):return
        for S in combinations(free,need):
            steps+=1
            if steps>500000:raise Limit('candidate search limit')
            bits=[0]*n
            for j in (*fixed,*S):bits[j]=1
            visit(i+1,[x-y for x,y in zip(C,bits)],prefix+[''.join(map(str,bits))])
    visit(0,C,[])
    return sorted(result)

def readings(M,c,L):
    n=len(M[0][0])
    ask=[];vals=[];prices=[]
    full=(1<<len(M))-1
    for i,j in coords(len(M[0]),n):
        if (i,j) in L:continue
        bits=sum(1<<k for k,r in enumerate(M) if r[i][j]=='1')
        if bits and bits!=full:
            ask.append((i,j));vals.append(bits);prices.append(c[i][j])
    return ask,vals,prices

def fixed_plan(M,c,L,limit=250000):
    ask,vals,prices=readings(M,c,L)
    points=[sum(1<<j for j,v in enumerate(vals) if v>>i&1) for i in range(len(M))]
    diffs={a^b for a,b in combinations(points,2)}
    needs=[]
    for s in sorted(diffs,key=lambda x:(x.bit_count(),x)):
        if not any(v&s==v for v in needs):needs.append(s)
    cuts=[sum(1<<j for j,x in enumerate(needs) if x>>i&1) for i in range(len(vals))]
    calls=0
    @lru_cache(None)
    def search(uncovered):
        nonlocal calls
        calls+=1
        if calls>limit:raise Limit('fixed-plan DP limit')
        if not uncovered:return 0,()
        b=needs[(uncovered&-uncovered).bit_length()-1]
        best=None
        for i in range(len(vals)):
            if not b>>i&1:continue
            z,F=search(uncovered&~cuts[i]);tr=(z+prices[i],tuple(sorted((*F,i))))
            if best is None or (tr[0],len(tr[1]),tr[1])<(best[0],len(best[1]),best[1]):best=tr
        return best
    total,ids=search((1<<len(needs))-1)
    search.cache_clear()
    return dict(cost=total,read=[ask[k] for k in ids],states=calls,obligations=len(needs))

def adaptive_plan(M,c,L,limit=250000):
    ask,vals,prices=readings(M,c,L);calls=0
    full=(1<<len(M))-1
    @lru_cache(None)
    def search(group):
        nonlocal calls
        calls+=1
        if calls>limit:raise Limit('adaptive DP limit')
        size=group.bit_count()
        if size==1:return (0,-1)
        best=None;seen=set()
        for i in sorted(range(len(vals)),key=lambda k:(prices[k],k)):
            y=group&vals[i];z=group^y
            if not y or not z:continue
            if min(y,z) in seen:continue
            seen.add(min(y,z))
            if best and prices[i]>=best[0]:continue
            if y.bit_count()>z.bit_count():y,z=z,y
            s=search(z)[0]
            if best and prices[i]+s>=best[0]:continue
            cost=prices[i]+max(s,search(y)[0])
            if best is None or cost<best[0]:best=(cost,i)
        return best
    def tree(group):
        n,i=search(group)
        if i<0:return dict(table=M[group.bit_length()-1])
        yes=vals[i]&group
        return dict(query=ask[i],remaining=n,zero=tree(group^yes),one=tree(yes))
    cost,_=search(full)
    strategy=tree(full)
    search.cache_clear()
    return dict(cost=cost,tree=strategy,states=calls)

def permutation_doc(c):
    n=len(c)
    check(n and all(len(r)==n and all(map(natural,r)) for r in c),'nonnegative square price matrix needed')
    check(all(c[i][j]<=c[i+1][j] and c[j][i]<=c[j][i+1] for i in range(n-1) for j in range(n)),'need nondecreasing rows and columns')
    steps=[(i,j) for i in range(n-1) for j in range(n-1-i)]
    stair=sum(c[i][j] for i,j in steps)
    F=sum(sum(row[:-1]) for row in c[:-1])
    bad=next(([i,j] for i in range(1,n-1) for j in range(1,n-1) if c[i][j]>c[i][0]+c[0][j]),None)
    add=all(c[i][j]+c[0][0]==c[i][0]+c[0][j] for i in range(n) for j in range(n))
    C=sum(c[i][i] for i in range(n-1)) if add else None
    adaptive=stair if bad is None else (max(stair,c[0][0]+c[1][1]) if n==3 else None)
    cert=None
    if bad is not None:
        i,j=bad
        cert=dict(rows=[0,i,n-1],columns=[0,j,n-1],staircase=c[0][0]+c[i][0]+c[0][j],adaptive=c[0][0]+c[i][j])
    return dict(additive=add,certificate_if_additive=C,adaptive=adaptive,fixed=F,staircase=stair,
                all_square_subtables_sharp=bad is None,failed_three_by_three=cert)

def perm_certificate(a,c):
    """Triangle price condition. Sufficient to consider leaving one or two true matches unqueried."""
    n=len(a);q=[r.index('1') for r in a]
    z=min(((c[i][q[j]] if i!=j else 0)-c[i][q[i]]-(c[j][q[j]] if j!=i else 0),i,j)
          for i in range(n) for j in range(n))
    _,i,j=z
    cells=sorted([(r,q[r]) for r in range(n) if r not in (i,j)]+([(i,q[j])] if i!=j else []))
    return dict(cost=sum(c[k][v] for k,v in cells),read=cells,method='one_or_two')

def row_scan(a,c):
    """Replay the optimal row policy on one realization, without a factorial-size decision tree."""
    left=list(range(len(c)));seen=[];price=0
    for i,row in enumerate(a):
        for j in left[:-1]:
            seen.append([i,j,int(row[j])]);price+=c[i][j]
            if row[j]=='1':break
        left.remove(row.index('1'))
    return dict(realized_cost=price,transcript=seen)

def solve(doc,do_plans=True):
    a,c,L=validate(doc)
    R,C=margins(a)
    out=dict(row_sums=R,col_sums=C,**shortest(a,L))
    if not L and set(R)==set(C)=={1}:
        try:
            p=permutation_doc(c)
            out['monotone_permutation']=p
            if all(c[i][j]<=c[i][0]+c[0][j] for i,j in coords(len(a),len(a))):
                out['certificate']=perm_certificate(a,c)
            if p['adaptive'] is not None and do_plans:
                out['adaptive']=dict(cost=p['adaptive'],method='row_scan',**row_scan(a,c))
        except ValueError:pass
    if 'certificate' not in out:
        try:out['certificate']=certificate(a,c,L)
        except Limit as e:out['certificate']=dict(limit=str(e))
    if do_plans:
        if not L and len(set(R))==len(set(C))==1 and 0<R[0]<len(a[0]):
            out['fixed']=dict(**fixed_regular(c),method='maximum_spanning_tree')
        if 'adaptive' in out and 'fixed' in out:
            out['completions']=__import__('math').factorial(len(a))
            return out
        try:M=options(a,L)
        except Limit as e:
            out['plan_limit']=str(e);return out
        out['completions']=len(M)
        for k,f in [('adaptive',adaptive_plan),('fixed',fixed_plan)]:
            if k in out:continue
            try:out[k]=f(M,c,L)
            except Limit as e:out[k]=dict(limit=str(e))
        if all('cost' in out[k] for k in ('certificate','adaptive','fixed')):
            check(out['certificate']['cost']<=out['adaptive']['cost']<=out['fixed']['cost'],'inconsistent prices')
            if 'monotone_permutation' in out:
                d=out['monotone_permutation']
                for key,item in [('adaptive','adaptive'),('certificate_if_additive','certificate'),('fixed','fixed')]:
                    check(d[key] in [None,out[item]['cost']],'permutation disagreement')
    return out

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('input',type=Path,nargs='?');p.add_argument('--local',action='store_true')
    p.add_argument('--permutation',type=int,help='closed formulas for any positive n (unit cost)')
    args=p.parse_args()
    try:
        if args.permutation is not None:
            n=args.permutation
            check(n>=1 and args.input is None,'choose a positive n without input')
            v=dict(n=n,certificate=n-1,adaptive=n*(n-1)//2,fixed=(n-1)**2)
        else:
            check(args.input is not None,'supply JSON or --permutation n')
            v=solve(json.loads(args.input.read_bytes()),not args.local)
        print(json.dumps(v,indent=2))
    except (TypeError,ValueError,OSError) as err:p.error(str(err))
