"""Stress the cost-ordered panel by independent path enumeration and interpolation."""
import json,sys,argparse
from pathlib import Path
from random import Random
from fractions import Fraction as F
from collections import Counter
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from verify import words,simulate,convert,read,observations,check
from panel import panel,construct
from pivots import pivots
from realize import solve


def observed(X,b,probes):
    return [str(simulate(X,b,q['word'])[0][q['row']][q['column']]) for q in probes]


def run():
    rng=Random(626723)
    def pick():return str(F(rng.randrange(-3,4),rng.randrange(1,5)))
    times=Counter()
    wh=read('weighted.json')
    check(panel(wh,['0','3/16'])==read('panel-result.json'))
    check(panel(wh,['0'])['determined_through']==8)
    for data,a in [(wh,['0']*3),(wh,['3/0']),(read('impossible.json'),None),(read('pair.json'),None)]:
        try:panel(data,a)
        except ValueError:times['rejected']+=1
        else:raise AssertionError('invalid request accepted')
    for round_no in range(270):
        c=rng.choice([{'A':1,'B':2},{'A':1,'B':1},{'A':2,'B':3},{'A':2,'B':1,'C':4}])
        limit=rng.randrange(0,6)
        b=rng.choice([1,1,2])
        ws=words(c,limit)
        if round_no%2:
            v={w:[[pick() for _ in range(b)] for _ in range(b)] for w in ws}
            d=dict(visible=b,costs=c,limit=limit,returns=v,cap=100)
        else:
            n=b+rng.randint(1,4)
            X={a:[[F(rng.randrange(-1,2)) for _ in range(n)] for _ in range(n)] for a in c}
            d=dict(cap=100,**observations(X,b,c,limit))
        ans=solve(d)
        d['cap']=ans['hidden_rank']
        p=panel(d)
        bytable=pivots(d)
        expected=[{k:u[k] for k in ['cost','word','row','column']} for u in bytable['probes']]
        check(expected==p['probes'],expected,p)
        times['matched_truncated_panels']+=1
        times['systems']+=1
        D=p['count']
        check(D==ans['free_parameters'])
        times['probes']+=D
        if D==0:
            check(ans['reach']+ans['observe']+max(c.values())<=limit)
            continue
        ts=[pick() for _ in range(D)]
        m=solve(dict(d,parameters=ts))
        check(construct(ans)==construct(m))
        vals=observed(convert(m['realization']),b,p['probes'])
        # A change of one specially normalized chart direction must
        # translate its probe by the old diagonal and leave earlier
        # readings alone, even at a nonzero chart origin.
        targets=[j for j,t in enumerate(bytable['probes']) if t['pivot'] is not None]
        if targets:
            j=targets[round_no%len(targets)]
            q=bytable['probes'][j];pivot=bytable['pivots'][q['pivot']]
            prefix=q['word'][:-len(pivot['suffix'][0])]
            origin=(prefix[:-1],q['row'])
            tree={(e['word'],e['index']):b+i for i,e in enumerate(m['certificate']['left'])}
            s=tree[origin] if origin[0] else origin[1]
            move=convert(m['realization'])
            for i,alpha in enumerate(pivot['coefficients']):
                move[prefix[-1]][s][b+i]+=F(alpha)/3
            prior=observed(move,b,p['probes'][:j+1])
            check(vals[:j]==prior[:j] and F(prior[-1])-F(vals[j])==F(q['diagonal'])/3)
            times['constant_pivot_translations']+=1
        restored=panel(d,vals)
        check(restored['parameters']==ts and restored['realization']==m['realization'],d)
        times['charts_restored']+=1
        # Every vector of requested scalar answers must itself be realizable.
        vals=[pick() for _ in range(D)]
        t=panel(d,vals)
        X=convert(t['realization'])
        check(vals==observed(X,b,p['probes']))
        for w in ws:check(simulate(X,b,w)[0]==[[F(v) for v in r] for r in d['returns'][w]])
        times['arbitrary_measurements']+=1
        # Compare independent completions agreeing on a partial panel,
        # even on cheaper words that are not explicitly measured.
        cut=rng.randrange(D)
        t=panel(d,vals[:cut])
        Y=convert(t['realization'])
        check(observed(Y,b,p['probes'][:cut])==vals[:cut])
        price=t['determined_through']+1
        alt=vals[:cut]+[str(1+F(vals[cut]))]+vals[cut+1:]
        U=convert(panel(d,alt)['realization'])
        for w in words(c,min(price-1,7)):
            check(simulate(X,b,w)[0]==simulate(Y,b,w)[0]==simulate(U,b,w)[0])
            times['forced_cheaper_words']+=1
        if price<=7:
            # On any fixed past, every entry at the next level depends
            # affinely on parameters, even when that word is not queried.
            # Use endpoints with the *same* determined cheaper observations.
            mid=[str((a+b)/2) for a,b in zip(map(F,panel(d,vals)['parameters']),map(F,t['parameters']))]
            Z=convert(solve(dict(d,parameters=mid))['realization'])
            for w in words(c,price):
                if sum(c[a] for a in w)!=price:continue
                a,bm,cm=[simulate(M,b,w)[0] for M in (X,Y,Z)]
                check(all(x+y==2*z for u,v,w0 in zip(a,bm,cm) for x,y,z in zip(u,v,w0)))
                times['affine_layer_words']+=1
    return dict(tests=dict(times))


if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--compare',type=Path)
    o=cli.parse_args()
    r=run()
    if o.compare:check(json.loads(o.compare.read_bytes())==r)
    print(json.dumps(r,indent=2))
