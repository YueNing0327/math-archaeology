"""Independent language enumeration and explicit adversaries for the guard panel."""
import sys,json,argparse
from pathlib import Path
from collections import Counter,defaultdict
from itertools import product
from random import Random
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from verify import check,read,cost,words,convert,observations,simulate
from guard import guard
from realize import solve


def all_by_def(doc):
    x=solve(doc)
    b=doc['visible'];c=doc['costs']
    L,R=[ [('',i) for i in range(b)]+[(p['word'],p['index']) for p in x['certificate'][name]]
            for name in ('left','right')]
    return {(s+u+t,i,j) for n in range(1,x['cap']-x['hidden_rank']+2)
      for u in map(''.join,product(c,repeat=n)) for s,i in L for t,j in R
      if cost(s+u+t,c)>doc['limit']}


def singleton(w,i,j,b,h,letters):
    # Exactly one exceptional word/entry if its length is at most h.
    # On the last layer the tail may include longer powers of w.
    k=len(w)
    T={a:[[0]*(h+b) for _ in range(h+b)] for a in letters}
    positions=[i]+list(range(b,b+k-1))+[j]
    for u,v,a in zip(positions,positions[1:],w):
        T[a][u][v]+=1
    if k<=h and i==j:
        extra=b+k-1
        T[w[-1]][positions[-2]][extra]-=1
        for a in letters:
            T[a][extra]=T[a][j][:]
    return T


def run():
    report=Counter();rng=Random(773)
    pair=read('pair.json')
    x=guard(pair,expand=True)
    check(x==read('guard-result.json') and x['additional_scalar_tests']==24)
    check(len(words(pair['costs'],17))-len(pair['returns'])==462)
    answers=[p['expected'] for p in x['probes']]
    check(guard(pair,observed=answers)['matched'])
    answers[0]='-1'
    check(guard(pair,observed=answers)['mismatch_indices']==[0])
    # Directly enumerate the unnormalized candidate set.
    for _ in range(120):
        b=rng.randint(1,2);h=rng.randint(0,3);n=h+b
        c=rng.choice([{'A':1,'B':1},{'A':2,'B':5},{'A':2,'B':1,'C':3}])
        X={a:[[rng.randint(-1,1) for _ in range(n)] for _ in range(n)] for a in c}
        d=dict(cap=h,**observations(X,b,c,rng.randint(0,4)))
        z=guard(d,expand=True)
        entries={(p['word'],p['row'],p['column']) for p in z['probes']}
        check(entries==all_by_def(d) and len(entries)==z['additional_scalar_tests'])
        report['distinct_query_sets']+=1
        report['scalar_probes']+=len(entries)
    # Every ordered reference/challenger pair of binary 2x2 two-mode systems.
    # For a rank-one reference observed through length two the guard must
    # have no false positive. For a zero-hidden reference only the direct
    # one-step return is fitted if the hidden part is not yet exposed.
    records=[]
    for bits in product((0,1),repeat=8):
        X={a:[bits[i:i+2],bits[i+2:i+4]] for a,i in zip('AB',(0,4))}
        d=observations(X,1,{'A':1,'B':1},3)
        raw={w:v[0][0] for w,v in d['returns'].items()}
        records.append((X,raw))
    for X,full in records:
        d=dict(cap=1,**observations(X,1,{'A':1,'B':1},2))
        tests=set(d['returns'])|{p['word'] for p in guard(d,expand=True)['probes']}
        for Y,other in records:
            check((full==other)==all(full[w]==other[w] for w in tests))
            report['binary_reference_pairs']+=1
    # Directly check all scalar supports through a further three steps.
    for h in range(5):
        b=2;f={'A':1,'B':2}
        seen=set()
        for k in range(1,h+2):
            for w in map(''.join,product(f,repeat=k)):
                for i,j in product(range(b),repeat=2):
                    X=singleton(w,i,j,b,h,f)
                    state={'':[[int(x==y) for y in range(b+h)] for x in range(b)]}
                    for length in range(1,h+5):
                        for v in map(''.join,product(f,repeat=length)):
                            M=state[v[:-1]];P=X[v[-1]]
                            out=[[0]*(b+h) for _ in range(b)]
                            for l,row in enumerate(M):
                                for e,a in enumerate(row):
                                    if a:
                                        for o,z in enumerate(P[e]):
                                            out[l][o]+=a*z
                            state[v]=out
                            if v==w:check(out[i][j]==1)
                            for l,t in product(range(b),repeat=2):
                                if out[l][t]:
                                    key=(v,l,t)
                                    check((l,t)==(i,j) and key not in seen)
                                    if k<=h or i!=j:check(w==v)
                                    else:check(w*(len(v)//k)==v)
                                    seen.add(key)
                    report['disjoint_support_witnesses']+=1
    return dict(checked=dict(report))

if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--compare',type=Path)
    opt=cli.parse_args()
    out=run()
    if opt.compare:check(json.loads(opt.compare.read_bytes())==out)
    print(json.dumps(out,indent=2))
