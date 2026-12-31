"""Independent finite checks, including explicit matrices, transcripts and graph optima."""
from collections import Counter
from itertools import combinations,product
import json, math, random, sys
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from plan import price,plan,audit,report


def require(x,*why):
    if not x:raise AssertionError(why)


def raw_matrices(q):
    # Matrix multiplication over the two smallest fields of characteristic 2.
    T=[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
    z=(0,)*4
    def mul(A,B):
        return tuple(T[A[i]][B[j]]^T[A[i+1]][B[j+2]] for i in [0,2] for j in [0,1])
    def add(A,B):
        return tuple(x^y for x,y in zip(A,B))
    mats=[x for x in product(range(q),repeat=4) if mul(x,x)==z]
    chart={(T[x][y],T[x][x],T[y][y],T[x][y]) for x,y in product(range(q),repeat=2)}
    require(len(mats)==q*q and chart==set(mats))
    scales={A:[tuple(T[s][x] for x in A) for s in range(q)] for A in mats}
    pairs={}
    for A,B in product(mats,repeat=2):
        d=mul(add(A,B),add(A,B))
        require(d==(d[0],0,0,d[0]))
        require((d==z)==(mul(A,B)==z)==(mul(B,A)==z))
        if A!=z:require((d==z)==(B in scales[A]))
        pairs[A,B]=int(d!=z)
    combos=0
    for a,b,c in product(mats,repeat=3):
        ok=not (pairs[a,b] or pairs[b,c] or pairs[c,a])
        st=True
        for u,v,w in product(scales[a],scales[b],scales[c]):
            m=add(add(u,v),w)
            combos+=1
            if mul(m,m)!=z:st=False
        require(st==ok)
    return dict(all_matrices=q**4,square_zero=len(mats),pairs=len(pairs),
                triples=len(mats)**3,combinations=combos),mats,pairs


def every_graph(mats,pairs):
    """Compare the actual matrices against mincuts, without invoking the chart for the expectation."""
    n=4
    edges=list(combinations(range(n),2))
    sig=set()
    for M in product(mats,repeat=n):
        axis=tuple(pairs[M[i],M[j]] for i,j in edges)
        if any(axis):sig.add((M.count((0,)*4),axis))
    ntests=0
    for counts in product(range(3),repeat=len(edges)):
        schedule=[(i,j,t) for (i,j),t in zip(edges,counts) if t]
        for z in range(3):
            w=min(sum(a*b for a,b in zip(counts,word)) for miss,word in sig if miss<=z)
            ans=audit(n,schedule,zeros=z,lost=1,flips=1)
            ntests+=1
            require(ans['minimum_cut']==w and ans['guaranteed']==(w>3))
            if w<=3:check_ambiguity(schedule,ans)
    return dict(matrices_per_plan=len(mats)**n,schedules=3**len(edges),support_limits=ntests)


def check_ambiguity(edges,ans):
    fail=ans['ambiguity'];U,V,Z=map(set,[ans['side_U'],ans['side_V'],ans['worst_zero']])
    require(U and V and not (U&V or U&Z or V&Z))
    require(len(Z)<=ans['zeros'] and U|V|Z==set(range(ans['n'])))
    expected=Counter()
    for i,j,k in edges:
        if i in U and j in V:expected[i,j]+=k
        if j in U and i in V:expected[j,i]+=k
    costs=Counter()
    for row in fail['crossing']:
        a,b=row['u'],row['v']
        require(expected.pop((a,b))==row['weight']==row['positive']+row['negative']+row['erased'])
        for k in ['positive','negative','erased']:
            require(row[k]>=0)
            costs[k]+=row[k]
    require(not expected)
    require(costs['positive']==fail['false_positives_good']<=ans['flips'])
    require(costs['negative']==fail['false_negatives_bad']<=ans['flips'])
    require(costs['erased']==fail['erased']<=ans['lost'])


def transcripts():
    count=0
    for n in range(7):
        for truth in product(range(2),repeat=n):
            need=[n+1]*(n+1)
            for obs in product([0,1,None],repeat=n):
                cost=max(obs.count(1),sum(x!=y and y!=None for x,y in zip(truth,obs)))
                k=obs.count(None)
                need[k]=min(need[k],cost)
            for b,e in product(range(n+1),repeat=2):
                count+=1
                require((min(need[:b+1])<=e)==(sum(truth)<=2*e+b))
    return count


def designs():
    """Use direct cut enumeration, including all possible zero sets."""
    total=cuts=0
    for n in range(2,11):
        for z in range(n-1):
            cases=[]
            for t in itertools_zero_sets(n,z):
                live=sorted(set(range(n))-set(t))
                for mask in range(1,(1<<len(live))//2):
                    A=[i for j,i in enumerate(live) if mask>>j&1]
                    B=list(set(live)-set(A))
                    cases.append([(x,y) for x in A for y in B])
            for d in range(1,2*(n-z-1)+3):
                flips=(d-1)//2;lost=(d-1)%2
                doc=plan(n,z,lost,flips)
                matrix=[[0]*n for _ in range(n)]
                for i,j,k in doc['edges']:
                    matrix[i][j]=matrix[j][i]=k
                width=min(sum(matrix[i][j] for i,j in cross) for cross in cases)
                require(width==d,(n,z,d,width))
                require(sum(map(sum,matrix))==2*doc['minimum'])
                require(max(map(max,matrix))==math.ceil(d/(n-z-1)))
                total+=1;cuts+=len(cases)
    return dict(designs=total,actual_cuts=cuts)


def itertools_zero_sets(n,z):
    for r in range(z+1):
        yield from combinations(range(n),r)


def all_schedules():
    """Minimum by enumeration of total weight <= L schedules; no price formula used in enumeration."""
    total=criteria=0
    for n,limit in [(2,20),(3,20),(4,13),(5,9)]:
        E=list(combinations(range(n),2));L=len(E)
        # Distinct cuts by their incident indices; identify a cut with its complement.
        trials=set()
        for x in product(range(3),repeat=n):
            if 1 in x and 2 in x:
                trials.add((x.count(0),tuple(i for i,(a,b) in enumerate(E) if {x[a],x[b]}=={1,2})))
        best={}
        for cost in range(limit+1):
            for positions in combinations(range(cost+L-1),L-1):
                v=(-1,)+positions+(cost+L-1,)
                w=[b-a-1 for a,b in zip(v,v[1:])]
                exact=[limit+1]*(n-1)
                for z,cut in trials:
                    c=sum(w[k] for k in cut)
                    if c<exact[z]:exact[z]=c
                worst=limit+1
                for z,val in enumerate(exact):
                    worst=min(worst,val)
                    for d in range(1,worst+1):best.setdefault((z,d),cost)
                total+=1
        for z,d in product(range(n-1),range(1,limit+1)):
            criteria+=1
            need=price(n,z,d-1,0)['minimum']
            require(best.get((z,d))==(need if need<=limit else None),n,z,d)
    return dict(plans=total,criteria=criteria)


def limits():
    trials=[]
    for doc in [dict(n=2,edges=[[0,0]]),dict(n=1,zeros=2,edges=[]),dict(n=True,edges=[]),
                dict(n=4,edges=[[-1,0,2]]),dict(n=5,edges=[[0,2,0]]),dict(n=4,edges=[[0,4]]),
                dict(n=0,edges=[],extra=''),dict(n=60,zeros=29,edges=[])]:
        try:report(doc)
        except ValueError:trials.append(True)
        else:raise AssertionError('accepted invalid or outsize audit')
    for n in [0,1,2,3,5]:
        x=report(plan(n,zeros=n,flips=8))
        require(x['guaranteed'])
    return len(trials)


def main():
    first,T,p=raw_matrices(2)
    results=dict(two=first,four=raw_matrices(4)[0],cuts=every_graph(T,p),
                 noisy_cases=transcripts(),generated=designs(),
                 optima=all_schedules(),rejections=limits())
    for f in ['star','robust']:
        sample=json.loads((here/(f+'.json')).read_bytes())
        results[f]=report(sample)
    print(json.dumps(results,indent=2))
if __name__=='__main__':main()
