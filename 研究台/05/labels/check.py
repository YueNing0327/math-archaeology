"""Small independent coefficient checks and explicit Hamilton packets, standard library."""
from itertools import permutations
from math import factorial,prod
from collections import Counter
import json

def must(ok):
    if not ok:raise ArithmeticError('certificate failed')
def V(x):
    return prod(y-a for j,y in enumerate(x) for a in x[:j])
def power(x,p):
    if x==0:return None
    r=0
    while x%p==0:x//=p;r+=1
    return r

def coefficient(p,c,B):
    d=len(B);n=p*d
    A=[[int(i//p==j//p)*c[i//p][(j-i)%p]+B[i//p][j//p] for j in range(n)] for i in range(n)]
    mu=sum(A[0])%p
    must(all(sum(row)%p==mu for row in A))
    aut=total=0
    standard=tuple(range(n))
    den=V(standard)
    nz=[[(i,a) for i,a in enumerate(row) if a] for row in A]
    for x in permutations(standard):
        aut+=all(A[x[i]][x[j]]==a for i,row in enumerate(A) for j,a in enumerate(row))
        y=[sum(a*x[i] for i,a in row) for row in nz]
        if len(set(y))==n:
            total+=V(x)*V(y)
    val,rem=divmod(total,den**2)
    must(not rem and not val%aut)
    N=n*(n-1)//2
    must((val-factorial(n)*mu**N)%(p*aut)==0)
    if mu and (factorial(n)//aut)%p:
        must(power(val,p)==power(factorial(n),p))
    return dict(n=n,p=p,mu=mu,aut=aut,coefficient=(-1)**N*val,valuation=power(val,p))
def edge(u,v):
    must(u!=v)
    return (u,v) if u<v else (v,u)
def edges(c):
    return {edge(x,y) for x,y in zip(c,c[1:]+c[:1])}
def tour(E,n):
    adj=[[] for _ in range(n)]
    for x,y in E:
        adj[x].append(y);adj[y].append(x)
    must(len(E)==n and all(len(row)==2 for row in adj))
    out=[0,adj[0][0]]
    for _ in range(n-2):
        a,b=adj[out[-1]]
        out.append(a if a!=out[-2] else b)
    must(len(set(out))==n and edges(out)==E)
    return out

def lift(p,step,last):
    full=[(k,c) for k,piece in enumerate(last,1) for c in piece]
    b=len(full[0][1]);n=p*b
    shifts={0:list(range(b))}
    for i,(_,c) in enumerate(full,1):
        for side in [1,-1]:
            a=[None]*b
            for j,x in enumerate(c):a[x]=c[(j+side)%b]
            shifts[side*i]=a
    def at(block,x):return (step*block%p)*b+x
    def match(k,i):
        if k==p-1:return {1:0,-1:1,0:-1}.get(i,i)
        if k==p-2 and abs(i)==1:return i
        return -i if k%2 else i
    loops=[]
    for i in shifts:
        outer={edge(at(k,x),at(k+1,shifts[match(k,i)][x])) for k in range(p) for x in range(b)}
        path=tour(outer,n)
        if i>0 and full[i-1][0]==step:
            inner=full[i-1][1]
            inside={edge(at(k,x),at(k,y)) for k in range(p) for x,y in edges(inner)}
            for k in range(p-1):
                follow=dict(zip(path,path[1:]+path[:1]))
                perm=shifts[match(k,i)]
                for x,y in sorted(edges(inner)):
                    a,c=at(k,x),at(k,y)
                    u,v=at(k+1,perm[x]),at(k+1,perm[y])
                    if (follow[a]==u)==(follow[c]==v):break
                else:raise ArithmeticError('odd cycle')
                cut={edge(a,u),edge(c,v)}
                offer={edge(a,c),edge(u,v)}
                must(offer<=inside and cut<=outer)
                inside=inside-offer|cut;outer=outer-cut|offer
                path=tour(outer,n)
            loops.append(tour(inside,n))
        loops.append(path)
    return loops

def validate(p,depth):
    packets=[[[i*s%p for i in range(p)]] for s in range(1,(p+1)//2)]
    for _ in range(1,depth):
        packets=[lift(p,s,packets) for s in range(1,(p+1)//2)]
    n=p**depth
    counts=Counter()
    for s,packet in enumerate(packets,1):
        must(len(packet)==(n-1)//(p-1))
        for c in packet:
            must(len(c)==n and sorted(c)==list(range(n)))
            for x,y in edges(c):
                counts[x,y]+=1
                digit=n//p
                while x//digit==y//digit:digit//=p
                must((x//digit-y//digit)%p in (s,p-s))
    must(len(counts)==n*(n-1)//2 and set(counts.values())=={1})
    return dict(p=p,m=depth,vertices=n,packets=len(packets),each=len(packets[0]),edges=len(counts))

if __name__=='__main__':
    tests=[(2,[[1,0],[0,1]],[[1,2],[3,0]]),
           (3,[[0,1,1],[1,0,1]],[[1,-2],[3,1]]),
           (3,[[1,-1,0]]*2,[[0,1],[1,0]]),
           (3,[[0,1,1]]*3,[[0,1,0],[0,0,1],[1,0,0]])]
    print(json.dumps(dict(matrices=[coefficient(*t) for t in tests],
        decompositions=[validate(*t) for t in [(3,2),(5,2),(7,2),(5,3),(3,4),(7,3)]]),indent=2))
