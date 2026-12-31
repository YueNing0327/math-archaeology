"""Brute comparisons, exact entropy identities, and independent replays of previous tools."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter
import math,random,sys,json,hashlib
from fractions import Fraction
D=Path(__file__).resolve().parent
sys.path[:0]=[str(D),str(D.parent/'reuse'),str(D.parent/'reuse'/'interface'),str(D.parent/'reuse'/'costs')]
import fibers,audit,curves,ledger
def check(t): 
    if not t:raise ValueError('certificate check failed')
def direct(v):
    n=len(v).bit_length()-1
    pairs=[]
    for j in range(n):
        table=Counter()
        for i,y in enumerate(v):
            s=format(i,'0%db'%n)
            table[s[:j]+s[j+1:]]+=y
        pairs.append([table[k] for k in sorted(table)])
    return pairs
def recover_all(m):
    rows=m[-1];ans=[]
    for vals in product(*(range(x+1) for x in rows)):
        w=[u for x,y in zip(rows,vals) for u in (y,x-y)]
        if direct(w)==m:ans.append(w)
    return ans
def old(v):
    records=[dict(x=s[0],y=s[1],z=s[2]) for i,count in enumerate(v) for s in [format(i,'03b')]*count]
    h=audit.audit(records,['x','y'],'z')
    q=curves.fiber(dict(energy=curves.energy_from_histogram(Counter(x for x in v if x))))
    known=[list(filter(bool,v[j:j+2])) for j in range(0,len(v),2)]
    res=ledger.solve(known,1,12,40)
    check(res['baseline']==len(records)-h['min_errors'])
    return dict(M01=h,global_profile=q,goal12=res)
def brute(seed=511):
    rng=random.Random(seed)
    tested=0
    for n in range(1,4):
        for _ in range(80):
            v=[rng.randrange(3) for i in range(1<<n)]
            if not sum(v):v[0]=1
            m=direct(v);check(fibers.marginals(v)==m)
            C=recover_all(m)
            for j in range(n):
                scores=[fibers.hits(w,j) for w in C]
                q=fibers.audit(m,target=j)
                check(q['count']==len(C) and min(scores)==q['unrestricted']['min_hits'] and max(scores)==q['unrestricted']['max_hits'])
                E=sum(y*y for y in v)
                for select,guard in [({'energy':E},lambda w:sum(y*y for y in w)==E),({'histogram':list(v)},lambda w:sorted(w)==sorted(v))]:
                    a=fibers.audit(m,target=j,**select)
                    check([t['table'] for t in a['compatible']]==list(filter(guard,C)))
                tested+=1
    return tested
def census():
    # Every distinct pair with identical labelled 2-D projections is a
    # nonzero parity move. Generate once, in the direction increasing 000.
    totals=Counter(); histogram=Counter();equal=Counter();maximum=Fraction(0)
    for n in range(4,17):
        for t in range(1,n//4+1):
            for cuts in combinations(range(n-4*t+7),7):
                endpoints=(-1,)+cuts+(n-4*t+7,)
                a,b,c,d,e,f,g,h=[y-x-1 for x,y in zip(endpoints,endpoints[1:])]
                totals[n]+=1
                if a+c+e+g!=b+d+f+h:continue
                equal[n]+=1
                A=[a,b+t,d+t,c,f+t,e,g,h+t];B=[a+t,b,d,c+t,f,e+t,g+t,h]
                check(sum(x*x for x in A)==sum(x*x for x in B))
                gap=abs(sum(max(A[i:i+2])-max(B[i:i+2]) for i in range(0,8,2)))
                check(5*gap<=n)
                if sorted(A)!=sorted(B):continue
                check(direct(A)==direct(B))
                histogram[n]+=1
                check(8*gap<=n)
                maximum=max(maximum,Fraction(gap,n))
    check(maximum==Fraction(1,8))
    return dict(pairs=sum(totals.values()),energy=sum(equal.values()),histogram=sum(histogram.values()),maximum=str(maximum))
def entropy_proof(file):
    cert=json.loads((D/file).read_bytes())
    t=cert['step'];K=cert['cap'];u=cert['proof']
    def primepowers(x):
        vals=[]
        for p in u['primes']:
            y=x;count=0
            while y>0 and y%p==0:y//=p;count+=x
            vals.append(count)
        return vals
    for x,y in product(range(K+1),repeat=2):
        values=[a-b+c-d for a,b,c,d in zip(*map(primepowers,(x+t,x,y,y+t)))]+[x-y]
        credit=u['z']*(x+y+t)+sum(a*b for a,b in zip(values,u['prices']))
        check(credit>=u['d']*max(-t,min(x-y,t)))
    def amounts(r):
        x=Counter();y=Counter();H=L=0
        for a,b,k in r:
            x[a]+=k;x[b+t]+=k;y[a+t]+=k;y[b]+=k
            L+=k*max(a,b+t);H+=k*max(b,a+t)
        check(sum(v*v*k for v,k in x.items())==sum(v*v*k for v,k in y.items()))
        # Remove common exponents of all cells by exact product on the small seed.
        def prod(c):return math.prod(v**(v*k) for v,k in c.items())
        if r is cert['rows']:check(prod(x)==prod(y))
        N=sum(v*k for v,k in x.items())
        return Fraction(H-L,N)
    check(amounts(cert['rows'])==Fraction(u['z'],u['d'])==Fraction(cert['best_gap']))
    B=cert['binary_rows'];size=sum(k for x,y,k in B)
    r=size//sum(k for x,y,k in cert['rows'])
    check(size.bit_count()==1 and B[:len(cert['rows'])]==[[x,y,r*k] for x,y,k in cert['rows']])
    check(all(x==y==0 for x,y,k in B[len(cert['rows']):]))
    check(amounts(B)==Fraction(cert['binary_audit']['gap']))
    return str(amounts(B))
if __name__=='__main__':
    out={}
    for n in range(3,11):
        l,r=fibers.witness(n)
        check(direct(l)==direct(r) and sorted(l)==sorted(r))
        q=fibers.audit(direct(l),histogram=l)
        check(q['attains_eighth'] and set(map(tuple,[u['table'] for u in q['compatible']]))=={tuple(l),tuple(r)})
    l,r=fibers.witness()
    a,b=old(l),old(r)
    check(a['global_profile']==b['global_profile'] and abs(a['M01']['conditional_bits']-b['M01']['conditional_bits'])<1e-12)
    out['previous']=[a,b]
    out['direct']=brute()
    out['three_bits_upto_16']=census()
    out['equal_entropy_energy']=[entropy_proof(f) for f in ('entropy.json','near.json')]
    for args in [dict(marginals=[[0]]),dict(marginals=[[3,1],[1,1]]),dict(marginals=direct(l),energy=1),dict(marginals=direct(l),histogram=[2]*8),dict(marginals=[[4]],target=-1)]:
        try:fibers.audit(**args)
        except ValueError:pass
        else:raise ArithmeticError('invalid input accepted')
    print(json.dumps(out,indent=2))
