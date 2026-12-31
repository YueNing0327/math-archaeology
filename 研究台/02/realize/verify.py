"""Independent finite checks. Compare a separate simulator, all-row rank tables,
semantic witnesses and the unmodified single-letter M245 engine.
"""
import json
import sys
import argparse
from pathlib import Path
from fractions import Fraction as F
from itertools import product,combinations
from random import Random
from collections import Counter, defaultdict
from hashlib import sha256

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from realize import solve
LEGACY=ROOT.parent/'older'/'round30'/'equal'
sys.path.insert(0,str(LEGACY))
import returnmap


def check(x,*extra):
    if not x:raise AssertionError(extra)


def mat(m):
    return [[F(x) for x in row] for row in m]


def draw(a):
    return [[str(x) for x in row] for row in a]


def convert(d):
    return {a:mat(m) for a,m in d.items()}


def read(f):
    return json.loads((ROOT/f).read_bytes())


def cost(w,c):
    return sum(c[a] for a in w)


def words(c,limit):
    out=['']
    for v in out:
        out.extend(v+a for a in c if cost(v,c)+c[a]<=limit)
    return sorted(out[1:],key=lambda w:(cost(w,c),w))


def simulate(model,b,w):
    # Propagate individual endpoint/first-hit-time classes, not a matrix identity.
    all_,first,time=[],[],[]
    for s in range(b):
        now={(s,0):F(1)}
        for j,a in enumerate(w,1):
            nxt=defaultdict(F)
            for (i,t),x in now.items():
                if x:
                    for k,y in enumerate(model[a][i]):
                        if y:nxt[k,t or (j if k<b else 0)] += x*y
            now=nxt
        z,u,f=([F(0)]*b for _ in range(3))
        for (i,t),v in now.items():
            if i<b:
                z[i]+=v
                if w and t==len(w):u[i]+=v
                f[i]+=v*t
        all_.append(z);first.append(u);time.append(f)
    return all_,first,time


def observations(model,b,c,limit):
    return dict(costs=c,limit=limit,visible=b,returns={w:draw(simulate(model,b,w)[0]) for w in words(c,limit)})


def rank(a):
    # Fraction-free row elimination, independent of the selected-prefix procedure.
    rows=[x[:] for x in a]
    r=0
    for j in range(len(rows[0]) if rows else 0):
        i=next((t for t in range(r,len(rows)) if rows[t][j]),None)
        if i is None:continue
        rows[i],rows[r]=rows[r],rows[i]
        for t in range(r+1,len(rows)):
            if rows[t][j]:
                x,y=rows[r][j],rows[t][j]
                rows[t]=[x*p-y*q for p,q in zip(rows[t],rows[r])]
        r+=1
    return r


def independent_minimum(doc):
    c,N,z,b=doc['costs'],doc['limit'],doc['returns'],doc['visible']
    # Expansion by all compositions of each word (inverse geometric series).
    U={}
    for w in z:
        result=[[F(0)]*b for _ in range(b)]
        for mask in range(1<<(len(w)-1)):
            cut=[0]+[j for j in range(1,len(w)) if (mask>>(j-1))&1]+[len(w)]
            blocks=[mat(z[w[u:v]]) for u,v in zip(cut,cut[1:])]
            for ports in product(range(b),repeat=len(blocks)+1):
                x=(-1)**mask.bit_count()
                for k,block in enumerate(blocks):x*=block[ports[k]][ports[k+1]]
                result[ports[0]][ports[-1]]+=x
        U[w]=result
    W=sorted(z,key=lambda w:cost(w,c))
    costs={w:cost(w,c) for w in W}
    levels=sorted(set(costs.values()))
    def tab(left,right):
        t=[[U[x+y][i][j] for y in W if costs[y]<=right for j in range(b)]
             for x in W if costs[x]<=left for i in range(b)]
        return rank(t)
    rows={i:tab(i,N-i)-tab(i-1,N-i) for i in levels}
    cols={i:tab(N-i,i)-tab(N-i,i-1) for i in levels}
    check(sum(rows.values())==sum(cols.values()))
    return sum(rows.values()),sorted(i for i in rows if rows[i]),sorted(i for i in cols if cols[i])


def first_diff(X,Y,b,c,bound,expected=None):
    # Independent exhaustive diagonal check in cost order. Use full path weights
    # aggregated only by final microstate. Reuse prefixes for expensive examples.
    def step(R,M):
        out=[[F(0)]*len(M) for _ in R]
        for i,row in enumerate(R):
            for j,t in enumerate(row):
                if t:
                    for k,u in enumerate(M[j]):
                        if u:out[i][k]+=t*u
        return out
    sx={'':[[F(i==j) for j in range(len(next(iter(X.values()))))] for i in range(b)]}
    sy={'':[[F(i==j) for j in range(len(next(iter(Y.values()))))] for i in range(b)]}
    for w in words(c,bound):
        sx[w]=step(sx[w[:-1]],X[w[-1]])
        sy[w]=step(sy[w[:-1]],Y[w[-1]])
        if any(x[:b]!=y[:b] for x,y in zip(sx[w],sy[w])):
            diff=cost(w,c)
            if expected is not None:check(diff==expected,w,diff,expected)
            return diff
    if expected is not None:raise AssertionError('missing predicted discrepancy')
    return None


def audit_example(doc,rng,full=True):
    b,c,N,h=doc['visible'],doc['costs'],doc['limit'],doc['cap']
    x=solve(doc)
    r=x['hidden_rank']
    if full:
        m,q,p=independent_minimum(doc)
        check(m==r,doc,x,m)
        check([v['cost'] for v in x['certificate']['left_levels'] if v['gain']]==q)
        check([v['cost'] for v in x['certificate']['right_levels'] if v['gain']]==p)
    if r>h:
        check(x['status']=='inconsistent')
        return x
    W=x['witness']
    A,B=convert(x['realization']),convert(W['alternative'])
    check_observations=lambda model:all(simulate(model,b,w)[0]==mat(raw) for w,raw in doc['returns'].items())
    check(check_observations(A))
    for u in x['predictions']:
        z,y,t=simulate(A,b,u['word'])
        check((z,y,t)==tuple(mat(u[label]) for label in ['all_returns','first_returns','first_time_mass']))
    if x['status']=='undetermined':
        check(check_observations(B))
        check(W['first_difference']==x['next_difference']>N)
    else:
        check(W['first_difference']==x['min_prefix']<=N)
        check(x['free_parameters']==0)
    if full:
        first_diff(A,B,b,c,W['first_difference'],W['first_difference'])
    # Evaluate a nonzero change of all affine parameters. An observed
    # collision here would indicate a noncanonical chart or a broken upper bound.
    slots=x['directions']
    if slots and full:
        t=[rng.choice([-2,-1,1,2]) for _ in slots]
        y=solve(dict(doc,parameters=t))
        Q=convert(y['realization'])
        check(check_observations(Q))
        for slot,scale in zip(slots,t):
            row=A[slot['mode']][slot['row']]
            for j,a in enumerate(slot['direction']):
                row[j+slot['start']]+=scale*F(a)
        check(Q==A)
        if x['minimum_model_threshold']<=8:
            check(first_diff(Q,convert(x['realization']),b,c,x['minimum_model_threshold']))
    return x


def run():
    rng=Random(3717);checked=Counter()
    for name in ('single','complete','weighted','impossible','pair','legacy-gap'):
        doc=read(name+'.json')
        got=solve(doc,pair=name=='pair')
        check(got==read(name+'-result.json'),name)
        if name=='pair':
            pair=got['pair_witness'];check(got['worst_case_prefix']==25)
            check(got['next_difference']==7 and got['next_opponent_hidden']==2)
            check(got['witness']['word']=='AAAB' and got['witness']['predicted']==[['1/16']])
            check(got['witness']['alternative_value']==[['17/16']])
            first_diff(convert(got['realization']),convert(got['witness']['alternative']),1,doc['costs'],7,7)
            check(pair['word']=='ABBBBBB' and got['universal_prefix']==28 and got['minimum_model_threshold']==17)
            first_diff(convert(pair['base']),convert(pair['challenger']),1,doc['costs'],25,25)
        if name=='complete':
            for limit,nfree,first in [(5,3,6),(6,2,8),(7,2,8),(8,1,9),(9,0,None)]:
                trial=dict(doc,limit=limit,returns={k:v for k,v in doc['returns'].items() if cost(k,doc['costs'])<=limit})
                r=solve(trial)
                check(r['free_parameters']==nfree and r.get('next_difference')==first)
        checked['saved_examples']+=1
    # Independent ground truth for the small binary switched systems.
    profiles=defaultdict(list)
    for bits in product(range(2),repeat=8):
        X={a:mat([bits[i:i+2],bits[i+2:i+4]]) for a,i in [('A',0),('B',4)]}
        for c,N in [({'A':1,'B':1},3),({'A':1,'B':2},6)]:
            doc=observations(X,1,c,N)
            # The hidden state is essential iff both an incoming and
            # outgoing entry exist. Their cheapest letters give the depths.
            start=[c[a] for a in c if X[a][0][1]]
            end=[c[a] for a in c if X[a][1][0]]
            r=int(bool(start and end))
            T=(min(start)+min(end)+max(c.values())) if r else 2*max(c.values())
            x=solve(dict(doc,cap=1,predict=['','ABA','ABBA','BAABAAB']))
            cuts=[]
            check(x['status']=='unique' and x['hidden_rank']==r and x['min_prefix']==T)
            for o in x['predictions']:
                z,u,f=simulate(X,1,o['word'])
                check([draw(z),draw(u),draw(f)]==[o[k] for k in ('all_returns','first_returns','first_time_mass')])
            B=convert(x['witness']['alternative'])
            first_diff(X,B,1,c,T,T)
            checked['binary_mode_systems_by_cost']+=1
            for n in range(N):
                y=solve(dict(doc,limit=n,cap=1,returns={k:v for k,v in doc['returns'].items() if cost(k,c)<=n}))
                check((y['status']=='unique')==(n>=T),bits,n,y)
                if n<T:
                    alt=y['witness']
                    first_diff(convert(y['realization']),convert(alt['alternative']),1,c,alt['first_difference'],alt['first_difference'])
                    check(alt['first_difference']>n)
                    # Check an independent known compatible original, not just
                    # the synthesized opponent, against the finite price set.
                    m=convert(y['realization'])
                    obs=observations(m,1,c,N)['returns']
                    observed=next((cost(w,c) for w in obs if obs[w]!=doc['returns'][w]),None)
                    if observed is not None:
                        A=y['first_price_spectrum']
                        prices={i+j+sum(z) for i,j in product(A['left'],A['right'])
                                for k in range(1,A['middle_lengths'][1]+1)
                                for z in product(c.values(),repeat=k)}
                        check(observed in prices and observed>=y['next_difference'])
                        checked['independent_first_prices']+=1
                cuts.append((y['worst_case_prefix'],y.get('next_difference')))
                checked['binary_complete_budget_cuts']+=1
            profiles[tuple(c.items())].append((doc['returns'],cuts))
    for weights,group in profiles.items():
        c=dict(weights)
        for (u,uc),(v,vc) in combinations(group,2):
            first=next((cost(w,c) for w in u if u[w]!=v[w]),None)
            if first is not None:
                for i in range(first):
                    check(uc[i]==vc[i] and uc[i][1]<=first<=uc[i][0])
            checked['all_system_pairs_by_cost']+=1
    # Arbitrary short signed prefixes (not generated by any fixed known model).
    for _ in range(105):
        b=rng.choice([1,1,2])
        c=rng.choice([{'x':1,'y':2},{'x':1,'y':1},{'x':2,'y':3},{'x':1,'y':3,'z':4}])
        N=rng.randint(0,4)
        v={w:[[rng.randrange(-1,2) for _ in range(b)] for _ in range(b)] for w in words(c,N)}
        doc=dict(cap=10,visible=b,costs=c,limit=N,returns=v,predict=['','xy','yx','yxxx'])
        m,q,p=independent_minimum(doc)
        x=audit_example(dict(doc,cap=m),rng)
        if m:
            too_small=solve(dict(doc,cap=m-1))
            check(too_small['status']=='inconsistent')
            checked['rejected_by_rank']+=1
        if x['free_parameters']:
            checked['affine_families']+=1
        checked['arbitrary_signed_prefixes']+=1
    # Rank-deficient rational examples with expensive late letters.
    for n in range(55):
        b=1+(n%3==0);s=b+n%3
        X={a:[[F(rng.randint(-1,1),rng.randint(1,4)) for _ in range(s)] for _ in range(s)] for a in 'AB'}
        c={'A':1,'B':2}
        doc=observations(X,b,c,rng.randrange(1,5))
        y=audit_example(dict(doc,cap=s-b,predict=['BBBA','BAABA','A']),rng)
        check(y['status']!='inconsistent')
        if y['status']=='undetermined':
            # Construct one opponent at each price in the advertised spectrum.
            r=y['hidden_rank'];A=convert(y['realization']);FAM=y['first_price_spectrum']
            costs={}
            for k in range(1,FAM['middle_lengths'][1]+1):
                for w in map(''.join,product(c,repeat=k)):
                    for l,j in product(FAM['left'],FAM['right']):
                        charge=l+j+cost(w,c)
                        if charge>doc['limit']:
                            costs.setdefault(charge,(l,w,j))
            check(min(costs)==y['next_difference'] and max(costs)==y['minimum_model_threshold'])
            for budget,(l,w,j) in costs.items():
                z=solve(dict(doc,cap=s-b),insert=(l,w,j,'-2/3'))
                alt=z['witness'];B=convert(alt['alternative'])
                first_diff(A,B,b,c,budget,budget)
                i,t=alt['entry']
                check(F(alt['alternative_value'][i][t])-F(alt['predicted'][i][t])==F(-2,3))
                checked['spectral_witnesses']+=1
            check(y['next_opponent_hidden']==r+len(costs[min(costs)][1])-1)
            for delay in range(s-b-r+1):
                pair=solve(dict(doc,cap=s-b),delay=delay)['pair_witness']
                charge=y['minimum_model_threshold']+delay*max(c.values())
                first_diff(convert(pair['base']),convert(pair['challenger']),b,c,charge,charge)
                checked['pair_delay_witnesses']+=1
        checked['random_signed_models']+=1
    # Compare all predictions, including the noncommuting matrix-valued Euler weights.
    for bits in product(range(-1,2),repeat=4):
        X={'a':mat([bits[:2],bits[2:]])}
        doc=observations(X,1,{'a':1},3)
        run_m245(doc,1,[0,1,2,3,5,7])
        checked['signed_M245']+=1
    doc=json.loads((LEGACY/'example.json').read_bytes())
    case=dict(returns={'a'*(j+1):m for j,m in enumerate(doc['returns'])})
    run_m245(case,doc['cap'],doc['predict'])
    checked['two_visible_M245']=1
    # A first block of zeros then a nonzero term can defeat testing only
    # the rank of each available rectangle. This six-step example is
    # inconclusive for the previous stopping rule, not for the staircase.
    short=read('legacy-gap.json')
    old=returnmap.solve(dict(cap=3,returns=list(short['returns'].values())))
    new=solve(short)
    check(old['status']=='undetermined' and new['status']=='inconsistent' and new['hidden_rank']==4)
    checked['resolved_legacy_gap']=1
    binary=read('weighted.json')
    for patch in [dict(cap=True),dict(cap=-1),dict(limit=4),dict(visible=2),dict(costs={'A':0,'B':3}),
        dict(returns={'A':[[1]],'AAA':[[2]]}),dict(returns={'':[[1]]}),dict(returns={'Y':[[0]]}),
        dict(returns=dict(binary['returns'],A=[[False]])),dict(returns=dict(binary['returns'],A=[[1.2]])),
        dict(returns=dict(binary['returns'],A=[['1/0']])),dict(predict='A'),dict(predict=['C']),dict(parameters=[1])]:
        try:solve(dict(binary,**patch))
        except ValueError:checked['malformed']+=1
        else:raise AssertionError(patch)
    return dict(checked=dict(checked),legacy_source_sha256=sha256((LEGACY/'returnmap.py').read_bytes()).hexdigest())


def run_m245(doc,h,steps):
    one=[doc['returns'][w] for w in sorted(doc['returns'],key=len)]
    old=returnmap.solve(dict(cap=h,returns=one,predict=steps))
    x=solve(dict(doc,cap=h,predict=['a'*n for n in steps]))
    for key in ('hidden_rank','min_prefix','reach','observe','status','universal_prefix'):
        check(x[key]==old[key],key,doc)
    for a,b in zip(x['predictions'],old['predictions']):
        for key in ('all_returns','first_returns','first_time_mass'):
            check(a[key]==b[key],key,a,b)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--compare',type=Path)
    opt=cli.parse_args()
    result=run()
    if opt.compare:check(result==json.loads(opt.compare.read_bytes()),'report mismatch')
    print(json.dumps(result,indent=2))
