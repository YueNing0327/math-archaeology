"""Finite minimax-game certificates for publicly randomized labelled compression."""
from functools import lru_cache
from itertools import product,permutations
from fractions import Fraction
from pathlib import Path
from collections import Counter
import argparse,json
root=Path(__file__).resolve().parent

def check(ok,msg):
    if not ok:raise ValueError(msg)

def read(p):return json.loads(p.read_bytes())

def match(h,r):return len(h)==len(r) and all(a==b or b=='?' for a,b in zip(h,r))

def partials(H):
    return {''.join(t) for h in H for t in product(*[(x,'?') for x in h])}

def menu(n):
    return ['?'*n]+['?'*i+b+'?'*(n-1-i) for i in range(n) for b in '01']

def valid(T,n):
    check(set(T)==set(menu(n)),'all and only single keys plus the empty key required')
    check(all(set(h)<=set('01') and match(h,k) for k,h in T.items()),'key not respected')

def can_win(T,r):
    return any(match(r,k) and match(h,r) for k,h in T.items())

def impossible(dual,d):
    # Search for a single deterministic table missing strictly less than d dual mass.
    # We do not restrict outputs to the class H or require saturation.
    rows=list(dual);n=len(rows[0]);K=menu(n)
    words=[''.join(t) for t in product('01',repeat=n)]
    effects=[]
    for k in K:
        masks={sum(1<<i for i,r in enumerate(rows) if match(r,k) and match(h,r)) for h in words}
        effects.append([x for x in sorted(masks) if not any(x!=y and (x|y)==y for y in masks)])
    choice=[[(j,x) for j,v in enumerate(effects) for x in v if (x>>i)&1] for i in range(len(rows))]
    @lru_cache(maxsize=None)
    def contradiction(todo,free,remain):
        if not todo:return False
        # Only previously unused messages can cover this row: a fixed message
        # has already removed every row it handles.
        i=min((i for i in range(len(rows)) if todo>>i&1),
              key=lambda i:(sum((free>>j)&1 for j,_ in choice[i]),-dual[rows[i]],i))
        if remain>=dual[rows[i]] and not contradiction(todo^(1<<i),free,remain-dual[rows[i]]):return False
        for j,x in choice[i]:
            if free>>j&1 and not contradiction(todo&~x,free^(1<<j),remain):return False
        return True
    check(contradiction((1<<len(rows))-1,(1<<len(K))-1,d-1),'dual upper bound fails')
    return contradiction.cache_info().misses

def verify(a):
    H=a['H'];d=a['d'];z=a['z'];dual=a['dual']
    n=len(H[0])
    check(1<=n<=4 and len(set(H))==len(H) and all(len(h)==n and set(h)<=set('01') for h in H),'class')
    R=partials(H)
    check(set(dual)<=R and sum(dual.values())==z and all(type(v)==int and v>0 for v in dual.values()),'dual')
    check(type(d)==int and 0<d<=z,'threshold')
    fail=Counter()
    check(sum(t['tickets'] for t in a['mix'])==z,'tickets')
    for t in a['mix']:
        T=t['table'];valid(T,n)
        check(type(t['tickets'])==int and t['tickets']>0,'weight')
        missed=[r for r in R if not can_win(T,r)]
        check(set(missed)==set(t['fail']),'misses')
        for r in missed:fail[r]+=t['tickets']
    check(max(fail.values())==d,'public guarantee')
    checked=impossible(dual,d)
    return dict(worst_hit_rate=str(Fraction(z-d,z)),rows=len(R),tables=len(a['mix']),dual_rows=len(dual),
                dual_mass=z,unavoidable_miss=d,states=checked)

def grow(T):
    # Anchor can alternate between endpoints. The old key is empty or retains coordinate 2.
    n=len(next(iter(T)))
    A='0000'+'1'*(n-4);B='0100'+'1'*(n-4)
    k=next(k for k,h in T.items() if h in (A,B) and all(v=='?' or i==1 for i,v in enumerate(k)))
    a=T[k];b=B if a==A else A
    return {**{m+'?':h+str(int(m==k)) for m,h in T.items()},'?'*n+'0':a+'0','?'*n+'1':b+'1'}

def family(n):
    check(type(n)==int and 4<=n<=256,'choose a width in 4..256')
    base=read(root/'nine.json')
    H=base['H']
    tables=[q['table'] for q in base['mix']]
    check(len(tables)==20 and all(q['tickets']==base['d'] for q in base['mix']),'uniform seed')
    for t in range(4,n):
        A='0000'+'1'*(t-4);B='0100'+'1'*(t-4)
        H=[h+'0' for h in H]+[A+'1',B+'1']
        tables=[grow(T) for T in tables]
    check(len(set(H))==2*n+1,'size')
    for T in tables:valid(T,n)
    return dict(n=n,H=H,uniform_tables=tables,worst_hit_rate='19/20')

def verify_family(n):
    f=family(n)
    H=f['H'];T=f['uniform_tables']
    R=partials(H)
    check(len(R)==(69+12*(n-4))*(1<<(n-4)),'closure size')
    # Enumerate all patterns matched by each table entry, independently of can_win.
    misses=Counter()
    for tbl in T:
        won=set()
        for key,h in tbl.items():
            won.update(''.join(t) for t in product(*[(b,'?') if k=='?' else (b,) for b,k in zip(h,key)]))
        misses.update(R-won)
    check(max(misses.values())==1,'failure overlap')
    return dict(n=n,concepts=len(H),rows=len(R),at_19_of_20=len(misses),at_20_of_20=len(R)-len(misses))

def symmetry(H):
    return {tuple(sorted(''.join(str(int(h[j])^flip[i]) for i,j in enumerate(perm)) for h in H))
            for perm in permutations(range(4)) for flip in product([0,1],repeat=4)}

def games():
    seen=set()
    counts=Counter()
    g={}
    for stem in ['six','other1','other2','other3','other4','nine']:
        a=read(root/(stem+'.json'));proved=verify(a)
        ids=symmetry(a['H'])
        check(not (seen & ids),'orbit duplication')
        seen.update(ids);counts[proved['worst_hit_rate']]+=len(ids)
        g[stem]=dict(**proved,orbit=len(ids))
    census=read(root.parent/'decoder'/'census.json')
    expected=set()
    for r in census['representatives']:
        if r['status']=='gap':expected.update(symmetry(r['concepts']))
    check(seen==expected and len(seen)==584,'uncovered class')
    return dict(games=g,classes=dict(counts))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--export',type=int,help='print the uniform twenty-table strategy in dimension n')
    p.add_argument('--through',type=int,default=9)
    p.add_argument('--input',type=Path,help='check an arbitrary minimax certificate')
    a=p.parse_args()
    if a.input:
        seed=read(a.input)
        if 'perfect' in seed:
            check(all(can_win(seed['perfect'],r) for r in partials(seed['H'])),'invalid perfect table')
            check(set(seed['perfect'])<=set(menu(len(seed['H'][0]))) and all(len(h)==len(seed['H'][0]) and set(h)<=set('01') for h in seed['perfect'].values()),'bad table')
            result=dict(worst_hit_rate='1')
        else:result=verify(seed)
    elif a.export is not None:result=family(a.export)
    else:
        check(4<=a.through<=12,'direct expansion supported to dimension 12')
        result=games()
        result['family']=[verify_family(j) for j in range(4,a.through+1)]
    print(json.dumps(result,indent=2))
