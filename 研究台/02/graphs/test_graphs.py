"""Independent finite checks by enumerating bit tables and subsets of actual readings."""
from __future__ import annotations
from itertools import product,permutations,combinations
from functools import lru_cache
from collections import Counter,defaultdict
from pathlib import Path
import json,sys,random
sys.path.insert(0,str(Path(__file__).resolve().parent))
import binary as b
import uniform as u

def valid(v,label):
    if not v:raise ValueError(label)

def space(m,n):
    def rows(w):return tuple(''.join(str(w>>(i*n+j)&1) for j in range(n)) for i in range(m))
    bins=defaultdict(list)
    for w in range(1<<(m*n)):
        t=rows(w)
        s=tuple(sum(map(int,h)) for h in t)+tuple(sum(map(int,z)) for z in zip(*t))
        bins[s].append(w)
    return rows,bins

def togrid(z,m,n):
    return [list(z[i*n:i*n+n]) for i in range(m)]

def flat(x,n):
    return sum(1<<(n*i+j) for i,row in enumerate(x) for j,s in enumerate(row) if s=='1')

def mask(E,n):
    return sum(1<<(n*i+j) for i,j in E)

def brute(M,C):
    """All subsets and an independent minimax recursion over explicit consistent-table tuples."""
    @lru_cache(None)
    def plan(T):
        if len(T)<=1:return 0
        candidates=[]
        for j,c in enumerate(C):
            A=tuple(w for w in T if not w>>j&1)
            B=tuple(w for w in T if w>>j&1)
            if A and B:candidates.append(c+max(plan(A),plan(B)))
        return min(candidates)
    adaptive=plan(tuple(M));plan.cache_clear()
    local={w:sum(C)+1 for w in M};fixed=sum(C)
    for cut in range(1<<len(C)):
        cost=sum(v for i,v in enumerate(C) if cut>>i&1)
        ids=Counter(w&cut for w in M)
        if len(ids)==len(M):fixed=min(fixed,cost)
        for w in M:
            if ids[w&cut]==1:local[w]=min(local[w],cost)
    return local,adaptive,fixed

def tree_cost(result,M,c):
    root=result['tree'];leaves=set()
    def visit(node,S):
        if 'table' in node:
            t=tuple(node['table'])
            valid(S==[t],('leaf',S,t));leaves.add(t);return 0
        i,j=node['query']
        A=[t for t in S if t[i][j]=='0']
        B=[t for t in S if t[i][j]=='1']
        valid(A and B,'split')
        v=c[i][j]+max(visit(node['zero'],A),visit(node['one'],B))
        valid(v==node['remaining'],'tree cost')
        return v
    v=visit(root,M)
    valid(len(leaves)==len(M) and v==result['cost'],'all paths')

def independent_cases():
    rng=random.Random(903)
    rows,bins=space(2,3);total=0
    for group in bins.values():
        for locked in range(64):
            by=defaultdict(list)
            for w in group:by[w&locked].append(w)
            for M in by.values():
                prices=[rng.randrange(6) for _ in range(6)]
                C=brute(M,prices)
                c=togrid(prices,2,3)
                L={(i,j) for i in range(2) for j in range(3) if locked>>(3*i+j)&1}
                for w in M:
                    a=list(rows(w))
                    MM=sorted(map(rows,M))
                    valid(b.options(a,L)==MM,'candidate list')
                    out=b.solve(dict(table=a,locked=[list(p) for p in L],cost=c))
                    z=tuple(out[k]['cost'] for k in ('certificate','adaptive','fixed'))
                    valid(z==(C[0][w],C[1],C[2]),('prices',w,z,C))
                    p=mask(out['certificate']['read'],3);q=mask(out['fixed']['read'],3)
                    valid(not (p|q)&locked and sum((u&p)==(w&p) for u in M)==1 and len({u&q for u in M})==len(M),'witness')
                    if 'tree' in out['adaptive']:tree_cost(out['adaptive'],MM,c)
                    total+=1
    return total

def all_three():
    m=n=3;rows,bins=space(m,n);total=Counter()
    for group in bins.values():
        for w in group:
            a=rows(w);others=[x^w for x in group if x!=w]
            for locked in range(512):
                L={(k//3,k%3) for k in range(9) if locked>>k&1}
                ans=b.shortest(a,L);valid_diffs=[v for v in others if not (v&locked)]
                nearest=[min((x.bit_count() for x in valid_diffs if x>>k&1),default=None) for k in range(9)]
                valid(ans['edit_counts']==togrid(nearest,m,n),('counts',w,locked))
                got=ans['alternative']
                valid((got is None)==(not valid_diffs)==ans['unique'],'uniqueness')
                if got:
                    delta=flat(got,n)^w
                    valid(delta in valid_diffs and mask(ans['shortest'],n)==delta and len(ans['shortest'])==min(map(int.bit_count,valid_diffs)),'nearest witness')
                    if not locked:valid(delta.bit_count()==4,'full four-cell criterion')
                total[str(len(ans['shortest'] or []))]+=1
    return dict(total)

def permutation(n):
    return [tuple('0'*j+'1'+'0'*(n-1-j) for j in p) for p in permutations(range(n))]

def price_cases():
    M=permutation(3);W=[flat(x,3) for x in M]
    results=Counter()
    for grid in product(*[list(combinations_with_replacement(range(4),3))]*3):
        if any(any(x>y for x,y in zip(a,z)) for a,z in zip(grid,grid[1:])):continue
        local,p,f=brute(W,[x for r in grid for x in r]);report=b.permutation_doc(grid)
        valid(p==report['adaptive'] and f==report['fixed'],'3x3 adaptive, fixed')
        valid(p==max(b.row_scan(a,grid)['realized_cost'] for a in M),'3x3 policy')
        valid((p==report['staircase'])==report['all_square_subtables_sharp'],'3x3 threshold')
        for a,w in zip(M,W):
            out=b.solve(dict(table=list(a),cost=list(map(list,grid))))
            valid(out['certificate']['cost']==local[w],'3x3 certificate')
        results['all_3x3']+=1;results['strict_3x3']+=int(p>report['staircase'])
    M=permutation(4)
    for i,c in enumerate([
          [[0,0,0,0],[0,1,1,1],[0,1,1,1],[0,1,1,1]],
          [[1,1,3,6],[2,3,5,7],[3,4,6,9],[10,11,12,1000]],
          [[x+y for x in [0,1,3,8]] for y in [0,0,4,7]],
          [[int(i>=2)]*4 for i in range(4)]
          ]):
        report=b.permutation_doc(c)
        p=b.adaptive_plan(M,c,set())['cost']
        f=b.fixed_plan(M,c,set())['cost']
        if report['adaptive'] is not None:
            valid(p==report['adaptive']==max(b.row_scan(x,c)['realized_cost'] for x in M),'4x4 threshold')
        valid(f==report['fixed'],'4x4 fixed')
        for x in M:
            cost=b.certificate(x,c,set())['cost']
            if report['additive']:valid(cost==report['certificate_if_additive'],'additive')
        results['explicit_4x4']+=1
    for n in range(2,9):
        a=sorted((j*j+7*j)%13 for j in range(n))
        z=sorted((2*j*j+1)%13 for j in range(n))
        c=[[x+y for y in z] for x in a]
        d=b.permutation_doc(c)
        valid(d['additive'] and d['adaptive']==sum((n-1-i)*(x+y) for i,(x,y) in enumerate(zip(a,z))),'cost formula')
        valid(d['fixed']==(n-1)*d['certificate_if_additive'],'fixed formula')
        for w in permutations(range(n)):
            x=['0'*i+'1'+'0'*(n-i-1) for i in w]
            v=b.perm_certificate(x,c)
            valid(v['cost']==d['certificate_if_additive'],'matching')
            if n<=6:
                valid(b.shortest(x,set(v['read']))['unique'],'local certification')
                valid(b.row_scan(x,c)['realized_cost']<=d['adaptive'],'adaptive upper')
            results['additive_tables']+=1
    return dict(results)

def combinations_with_replacement(values,n):
    return (v for v in product(values,repeat=n) if sorted(v)==list(v))

def regular_cases():
    rng=random.Random(4321);count=Counter()
    for m in range(2,17):
        for n in range(2,17):
            for r in range(1,n):
                if m*r%n:continue
                c=m*r//n
                cost=[[rng.randrange(9) for _ in range(n)] for _ in range(m)]
                fixed=u.fixed(cost)
                valid(len(fixed['read'])==(m-1)*(n-1),'query count')
                for k in range(2,min(m,n)+1):
                    rows=rng.sample(range(m),k);cols=rng.sample(range(n),k)
                    D=u.two_tables(m,n,r,rows,cols)
                    x,y=D['left'],D['right']
                    for a in x,y:
                        valid(all(z.count('1')==r for z in a) and all(z.count('1')==c for z in zip(*a)),'regular')
                    wanted={(i,j) for i,j in zip(rows,cols)}|{(i,j) for i,j in zip(rows,cols[1:]+cols[:1])}
                    valid({(i,j) for i in range(m) for j in range(n) if x[i][j]!=y[i][j]}==wanted,'cycle')
                    received=[(i,j,int(x[i][j])) for i,j in fixed['read']]
                    valid(u.decode(m,n,r,received)==x,'tree decoding')
                    count[D['method']]+=1
    for m,n,r in [(4,4,1),(4,4,2),(4,4,3),(2,6,3),(3,3,2)]:
        c=m*r//n
        rows,bins=space(m,n)
        M=sorted(map(rows,bins[(r,)*m+(c,)*n]))
        for _ in range(3):
            cost=[[rng.randrange(10) for _ in range(n)] for _ in range(m)]
            valid(u.fixed(cost)['cost']==b.fixed_plan(M,cost,set())['cost'],'regular fixed')
            count['independent_fixed']+=1
    return dict(count)

def large():
    for n in range(2,20):
        a=['0'*i+'1'+'0'*(n-i-1) for i in range(n)]
        locks={(i,j) for i in range(n) for j in range(n) if j not in (i,(i+1)%n)}
        d=b.shortest(a,locks)
        valid(len(d['shortest'])==2*n,'long cycle')
    return 18

def main():
    print(json.dumps(dict(two_rows=independent_cases(),three_rows=all_three(),
        price_cases=price_cases(),regular=regular_cases(),long=large()),indent=2))
if __name__=='__main__':main()
