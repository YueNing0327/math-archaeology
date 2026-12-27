"""Exact finite checks for single.md (Python 3.11+, standard library).

Checks: integral vs fractional perfect matchings by exhaustive permutations;
complete simple-cycle LP vs endpoint LP vs integral partition recursion;
primal and dual witnesses for all denominators in the positive family.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from importlib.util import spec_from_file_location, module_from_spec
from itertools import permutations, product
from math import ceil, floor
from pathlib import Path
from random import Random
import single

spec = spec_from_file_location("simplex", Path(__file__).resolve().parents[1]
                               / "recursive-transfer" / "flow5.py")
simplex = module_from_spec(spec)
spec.loader.exec_module(simplex)


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def lp(A, b, c):
    x,y,_=simplex.optimize(A,b,c)
    check(all(v>=0 for v in x.values()),"negative primal")
    for row,rhs in zip(A,b):
        check(sum(row[j]*v for j,v in x.items())==rhs,"primal row")
    for j,cost in enumerate(c):
        check(sum(row[j]*p for row,p in zip(A,y) if row[j])<=cost,"dual column")
    value=sum((v*c[j] for j,v in x.items()),Q(0))
    check(value==sum(v*p for v,p in zip(b,y)),"dual objective")
    return value


def transport(m, supply, demand, cap):
    rows,cols=list(supply),list(demand)
    edges=list(product(rows,cols))
    A=[[int(i==a) for i,j in edges]+[0] for a in rows]
    A+=[[int(j==b) for i,j in edges]+[0] for b in cols]
    A.append([int(x==0 and y==1) for (_,x),(_,y) in edges]+[1])
    b=[supply[u] for u in rows]+[demand[v] for v in cols]+[cap]
    c=[int(i>=j) for (i,_),(j,_) in edges]+[0]
    return sum(supply.values())-lp(A,b,c)


def matching_checks():
    cases=noninteger=0
    rng=Random(165)
    for m in range(3,10):
        for rep in range(30 + max(m//2-1,0)):
            if rep < 30:
                count=rng.randrange(1,7)
                rows=[(rng.randrange(m),rng.randrange(2)) for _ in range(count)]
                cols=[(rng.randrange(m),rng.randrange(2)) for _ in range(count)]
            else:
                k=rep-28
                chosen=sorted(rng.sample(range(m),2*k))
                rows=cols=[(u,i%2) for i,u in enumerate(chosen)]
            outcomes=set()
            for order in permutations(cols):
                fee=sum(x==0 and y==1 for (_,x),(_,y) in zip(rows,order))
                wins=sum(i<j for (i,_),(j,_) in zip(rows,order))
                outcomes.add((fee,wins))
            for cap in range(min(x for x,_ in outcomes), max(x for x,_ in outcomes)+1):
                integer=max(w for x,w in outcomes if x<=cap)
                frac=max([Q(integer)]+[Q(w*(y-cap)+z*(cap-x),y-x)
                         for x,w in outcomes for y,z in outcomes if x<cap<y])
                exact=transport(m,Counter(rows),Counter(cols),cap)
                vectors=[[sum(x==z and i<t for i,x in rows)+sum(y==z and j>t for j,y in cols)
                          for t in range(m)] for z in (0,1)]
                reverse=cap+sum(x==1 for i,x in rows)-sum(y==1 for j,y in cols)
                dp,_=single.transport(*vectors,cap,reverse)
                check(frac==exact==dp and integer==floor(frac) and
                      frac.denominator<=m//2,("matching",rows,cols,cap))
                cases+=1
                noninteger+=frac.denominator>1
    check(noninteger>0,"missing fractional checks")
    print(f"Transport: {cases} exact LP vs permutation envelopes; {noninteger} fractional.")


def arcs(cycle):
    return tuple(zip(cycle,cycle[1:]+cycle[:1]))


def graph(q,m):
    vertices=range(m+2)
    inside=set(range(m))
    links=list(q)
    adj={v:[] for v in vertices}
    for a,b in links:
        adj[a].append(b)

    def grow(seq):
        for b in adj[seq[-1]]:
            if b==seq[0]:
                yield seq
            elif b>seq[0] and b not in seq:
                yield from grow(seq+(b,))

    cycles=[s for v in vertices for s in grow((v,))]
    item=[set(arcs(c)) for c in cycles]
    A=[[int(e in c) for c in item] for e in links]
    b=[q[e] for e in links]
    c=[int(set(ring)==inside) for ring in cycles]
    value=lp(A,b,c)
    choices=[[] for e in links]
    for j,ring in enumerate(item):
        indices=[links.index(e) for e in ring]
        for i in indices:
            choices[i].append((c[j],indices))

    @lru_cache(None)
    def dynamic(state):
        if not any(state):
            return 0
        i=min((i for i,v in enumerate(state) if v), key=lambda i:len(choices[i]))
        best=sum(state)+1
        for fee,indices in choices[i]:
            if not all(state[k] for k in indices):
                continue
            nxt=list(state)
            for k in indices:
                nxt[k]-=1
            best=min(best,fee+dynamic(tuple(nxt)))
            if not best:
                break
        return best

    target=Q(0)
    for ring,fee in zip(cycles,c):
        if not fee:
            continue
        supply={(i,x):q[v,x+m] for i,v in enumerate(ring) for x in (0,1) if q[v,x+m]}
        demand={(j,y):q[y+m,v] for j,v in enumerate(ring) for y in (0,1) if q[y+m,v]}
        L=q[ring[-1],ring[0]]-sum(q[u,v] for i,u in enumerate(ring) for v in ring[i+2:])
        target=max(target,L-transport(m,supply,demand,q[m,m+1]))
    integral=dynamic(tuple(b))
    table=[[q[i,j] for j in vertices] for i in vertices]
    actual=single.solve(table)
    check(value==target==actual["U"] and integral==ceil(target)==actual["I"],
          ("graph",m,q,value,target,integral))
    return value


def graph_checks():
    rng=Random(307)
    cases=positive=0
    for m in range(3,8):
        for _ in range(32):
            aggr=Counter()
            for a in range(rng.randrange(1,4)):
                aggr.update(arcs(tuple(range(m))))
            for t in range(rng.randrange(4)):
                extra=tuple(rng.sample(range(m+2),rng.randrange(2,m+3)))
                aggr.update(arcs(extra))
            positive+=int(graph(aggr,m)>0)
            cases+=1
    for k in (2,3,4):
        m=2*k
        q=Counter({e:m-1 for e in arcs(tuple(range(m)))})
        for i in range(m):
            q.update(arcs((i,m+i%2)))
        q.update(arcs((m,m+1)))
        check(graph(q,m)==1-Q(1,k),("alternating",k))
    print(f"Graphs: {cases} seeded cases ({positive} positive) and 3 sparse nonintegral cases.")

def prices():
    examples=checks=0
    for m in range(3,25):
        for k in range(1,m//2+1):
            endpoints=list(product(range(m),range(2)))
            u={(i,x):k-1-i//2+int(i%2==0 and x==1) if i<2*k else 0
               for i,x in endpoints}
            v={(i,y):i//2+int(i%2==1 and y==0) if i<2*k else k
               for i,y in endpoints}
            for (i,x),(j,y) in product(endpoints,repeat=2):
                check(u[i,x]+v[j,y]+int(x==0 and y==1)>=k*int(i<j),
                      ("dual inequality",m,k,i,x,j,y))
                checks+=1
            for h in range(1,k+1):
                G=m*(m+1)//2-2
                N=G*h+1
                q=Counter({e:h for e in permutations(range(m+2),2)})
                for e in arcs(tuple(range(m))):
                    q[e]+=N*(2*k-1)
                for i in range(2*k):
                    for e in arcs((i,m+i%2)):
                        q[e]+=N
                pi=Counter()
                for i,x in endpoints:
                    pi[i,x,(i+1)%m,x]+=h*k
                for i in range(2*k):
                    pi[i,i%2,(i+2)%(2*k),i%2]+=k*N-h
                    pi[i,i%2,(i+1)%(2*k),1-i%2]+=h
                rows=Counter()
                cols=Counter()
                wins=cross=0
                for (i,x,j,y),amount in pi.items():
                    rows[i,x]+=amount
                    cols[j,y]+=amount
                    wins+=(i<j)*amount
                    cross+=(x==0 and y==1)*amount
                check(cross==k*q[m,m+1], "quota")
                check(all(rows[i,x]==k*q[i,m+x] and cols[i,x]==k*q[m+x,i]
                          for i,x in endpoints), "marginals")
                dual=sum(q[i,m+x]*u[i,x]+q[m+x,i]*v[i,x] for i,x in endpoints)+h
                L=q[m-1,0]-sum(q[i,j] for i in range(m) for j in range(i+2,m))
                check(wins==dual and k*L-dual==k-h, ("positive family",m,k,h))
                if h==1 and (m<=10 or k==m//2):
                    table=[[q[i,j] for j in range(m+2)] for i in range(m+2)]
                    check(single.solve(table)["U"]==Q(k-h,k),"positive family tool")
                examples+=1
    print(f"Positive family: {examples} exact dual equalities and {checks} price checks.")


def all_pairs():
    table=single.example()
    check(single.solve(table,[8,7])["U"]==Q(2,3),"default")
    split=[[Q(v,5) for v in row] for row in table]
    obj=single.solve(split,all_pairs=True)
    check(obj["U"][6][7]==Q(2,15) and "I" not in obj and
          all("I" not in x and "copies" not in x for x in obj["forced"]),"non-integral")
    rng=Random(41)
    cases=0
    for n in range(5,8):
        for _ in range(8):
            q=Counter()
            for _ in range(3):
                q.update(arcs(tuple(rng.sample(range(n),rng.choice([n-2,n-2,n])))))
            table=[[q[i,j] for j in range(n)] for i in range(n)]
            obj=single.solve(table,all_pairs=True)
            check(len(obj["forced"])<=4,"count")
            for a in range(n):
                for b in range(a+1,n):
                    order=[u for u in range(n) if u not in (a,b)]+[a,b]
                    renumber={u:i for i,u in enumerate(order)}
                    q2=Counter({(renumber[i],renumber[j]):v for (i,j),v in q.items()})
                    value=graph(q2,n-2)
                    check(obj["U"][a][b]==obj["U"][b][a]==value,"pair values")
                    check(obj["I"][a][b]==obj["I"][b][a]==ceil(value),"pair integer")
                    cases+=1
    for n in (5,6,12,48):
        graph4=[[0]*n for _ in range(n)]
        for a,b in product((0,1),(2,3)):
            cycle=(a,b,*range(4,n))
            for i,j in arcs(cycle):
                graph4[i][j]+=1
        answers=single.solve(graph4,all_pairs=True)["forced"]
        check([v["U"] for v in answers]==[1]*4,"all four required")
    print(f"All-pair sweep: {cases} independently relabeled graph checks, four-way bound through n=48, and rational input OK.")


if __name__=="__main__":
    matching_checks()
    graph_checks()
    prices()
    all_pairs()
