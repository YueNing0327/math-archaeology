"""Exact finite diagnostics for a family of switched linear systems.

Matrices act on rows, left to right. An experiment uses one probability
distribution per segment, drawing the letter independently on every step.
All input numbers must be integers or rational strings. Python 3.10+.
"""
from __future__ import annotations
import sys,json,argparse,math,itertools
from pathlib import Path
from collections import Counter
from fractions import Fraction as Q
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'older'))
from round30.equal.returnmap import zeros,eye,mul,add,scale,transpose,show,number,rref

def need(cond,msg):
    if not cond:raise ValueError(msg)

def rational_rows(x,m,n):
    need(type(x)==list and len(x)==m and all(type(u)==list and len(u)==n for u in x),'incompatible matrix shape')
    return [list(map(number,t)) for t in x]

def matrix_is_probability(A):
    return all(min(x)>=0 and sum(x)==1 for x in A)

def some(A):
    return any(any(row) for row in A)

def nonzero(A):
    return next((i,j) for i,row in enumerate(A) for j,x in enumerate(row) if x)

def inverse(K):
    n=len(K)
    piv,M=rref([u+v for u,v in zip(K,eye(n))])
    need(piv==list(range(n)),'internal singular minor')
    return [u[n:] for u in M]

class Span:
    """Rows retained in nondecreasing cost. Each retained row is an actual observation."""
    def __init__(self):
        self.piv={};self.items=[]
    def include(self,meta,x):
        v=x[:]
        for p,b in self.piv.items():
            if v[p]:
                a=v[p];v=[y-a*z for y,z in zip(v,b)]
        p=next((i for i,w in enumerate(v) if w),None)
        if p is None:return False
        self.piv[p]=[u/v[p] for u in v];self.items.append((meta,x))
        return True
    def rows(self):return [u for tag,u in self.items]

def rowmul(row,M):return mul([row],M)[0]

def setup(doc):
    need(isinstance(doc,dict) and isinstance(doc.get('matrices'),dict) and doc['matrices'],'missing matrices')
    need(set(doc)<=set('matrices groups visible lift read'.split()),'unknown model field')
    M=doc['matrices'];letters=sorted(M)
    need(all(isinstance(k,str) and len(k)==1 and not k.isspace() for k in letters),'one non-space character per channel')
    raw=M[letters[0]]
    need(type(raw)==list and len(raw)>0,'empty matrix')
    n=len(raw)
    M={a:rational_rows(M[a],n,n) for a in letters}
    if set(doc)=={'matrices','groups'}:
        g=doc['groups']
        need(type(g)==list and len(g)==n and all(type(i)==int and 0<=i<n for i in g),'one zero-based group per state')
        b=max(g)+1
        c=Counter(g)
        need(len(c)==b,'nonempty groups must be consecutive from 0')
        R=[[Q(k==i) for k in range(b)] for i in g]
        L=[[Q(k==i,c[k]) for i in g] for k in range(b)]
    elif set(doc)=={'matrices','visible'}:
        b=doc['visible']
        need(type(b)==int and 1<=b<=n,'bad visible count')
        L=eye(n)[:b];R=transpose(L)
    else:
        need(set(doc)=={'matrices','lift','read'} and type(doc['lift'])==list,'choose groups, visible, or a (lift, read) pair')
        b=len(doc['lift'])
        need(1<=b<=n,'bad boundary dimension')
        L=rational_rows(doc['lift'],b,n);R=rational_rows(doc['read'],n,b)
        need(mul(L,R)==eye(b),'lift * read must be identity')
    P=mul(R,L);U=add(eye(n),P,-1)
    A={a:mul(mul(L,m),R) for a,m in M.items()}
    B={a:mul(mul(L,m),U) for a,m in M.items()}
    C={a:mul(mul(U,m),R) for a,m in M.items()}
    D={a:mul(mul(U,m),U) for a,m in M.items()}
    return M,L,R,A,B,C,D

def accessible(entries,steps,rev=False):
    pool=Span(); depth=1
    for a,E in entries.items():
        for i,row in enumerate(E):pool.include((a,i),row)
    z=0
    while z<len(pool.items):
        (w,i),u=pool.items[z];z+=1
        for a,D in steps.items():pool.include((a+w if rev else w+a,i),rowmul(u,D))
    return pool

def reduce_model(A,B,C,D):
    # If r=0 no hidden coordinates survive. Otherwise use an invertible
    # word-Hankel minor. Neither the observable nor reachable subspace alone suffices.
    forward=accessible(B,D)
    backward=accessible({a:transpose(c) for a,c in C.items()},{a:transpose(d) for a,d in D.items()},True)
    F,G=forward.rows(),backward.rows()
    K=mul(F,transpose(G)) if F and G else []
    I=rref(transpose(K))[0]
    J=rref(K)[0]
    r=len(I)
    cert=dict(reachable=len(F),observable=len(G),rank=r,
              prefix=[forward.items[i][0] for i in I],suffix=[backward.items[j][0] for j in J],
              minor=show([[K[i][j] for j in J] for i in I]))
    if not r:
        need(all(not some(mul(F,c)) for c in C.values()),'null realization failed')
        return cert,{}, {}, {}
    U=[F[i] for i in I];V=transpose([G[j] for j in J])
    H=mul(inverse(mul(U,V)),U)
    b={k:mul(v,V) for k,v in B.items()}
    c={k:mul(H,v) for k,v in C.items()}
    d={k:mul(mul(H,v),V) for k,v in D.items()}
    for k in A:
        need(mul(F,C[k])==mul(mul(F,V),c[k]),'exit mismatch')
        need(mul(mul(F,D[k]),V)==mul(mul(F,V),d[k]),'stay mismatch')
    return cert,b,c,d

def combined(A,B,C,D):
    if not B:return {a:show(M) for a,M in A.items()}
    return {a:show([x+y for x,y in zip(M,B[a])]+[x+y for x,y in zip(C[a],D[a])]) for a,M in A.items()}

def first_word(B,C,D):
    if not B:return None
    pool=accessible(B,D)
    for (s,i),u in pool.items:
        for a,m in C.items():
            for j,v in enumerate(rowmul(u,m)):
                if v:return (s+a,i,j,v)
    raise ValueError('internal nonminimal representation')

def cut_ranks(B,C,D,l,i,j):
    """For one entry at the first disagreement. Basis reduction is within a layer only."""
    def layers(entries,steps):
        p=Span()
        for u in entries:p.include(None,u)
        out=[p.rows()]
        for _ in range(l-2):
            q=Span()
            for u in out[-1]:
                for mat in steps:q.include(None,rowmul(u,mat))
            out.append(q.rows())
        return out
    left=layers([v[i] for v in B.values()],D.values())
    right=layers([transpose(v)[j] for v in C.values()],[transpose(v) for v in D.values()])
    return [len(rref(mul(x,transpose(y)))[0]) for x,y in zip(left,reversed(right))]

def cost_floor(order,cuts):
    need(type(order)==type(cuts)==int and 0<=cuts<order,'invalid order/cuts')
    t=order-cuts;q,r=divmod(order,t)
    return ((t+r)<<q)-t-1

def limit(order,letters,h):
    hi=order-(order+letters-1)//letters
    lo=0
    while lo<hi:
        mid=(lo+hi+1)//2
        if cost_floor(order,mid)<=h:lo=mid
        else:hi=mid-1
    return lo

def ticket_bound(r,m,extra):
    """Worst required changes for the earliest defect, None if no guarantee."""
    if not r or m==1:return 0
    if extra is None or extra>=4:return (r+1)//3
    if extra==3:
        if m==2:return (r+1)//3
        if m==3:return (3*r+2)//8
        return (2*r+1)//5
    if extra==2:return r//2
    if extra==1:return r
    return None

def grid(k,m,tickets=None):
    """Strict interior shifted rational simplex lattice. Unisolvent for degree k."""
    if m==1:yield (Q(1),);return
    degree=k if tickets is None else min(k,tickets-m)
    total=k+m if tickets is None else tickets
    for bars in itertools.combinations(range(degree+m-1),m-1):
        chain=(-1,)+bars+(degree+m-1,)
        yield tuple(Q(y-x+(total-degree-m if j==0 else 0),total) for j,(x,y) in enumerate(zip(chain,chain[1:])))

def mix(maps,x):
    m=next(iter(maps.values()))
    y=zeros(len(m),len(m[0]))
    for weight,t in zip(x,maps.values()):y=add(y,t,weight)
    return y

def schedule_values(M,L,R,A,schedule):
    reality=L
    coarse=eye(len(L))
    for k,x in schedule:
        m=mix(M,x);a=mix(A,x)
        for _ in range(k):
            reality=mul(reality,m);coarse=mul(coarse,a)
    return mul(reality,R),coarse

def info(M,L,R,A,seq):
    obs,naive=schedule_values(M,L,R,A,seq)
    dif=add(obs,naive,-1)
    need(some(dif),'internal false alarm')
    i,j=nonzero(dif)
    return dict(length=sum(k for k,x in seq),schedule=[dict(steps=k,weights={a:str(v) for a,v in zip(M,x)}) for k,x in seq],
                entry=[i,j],truth=show(obs),compressed=show(naive),difference=show(dif))

def audit_segments(M,L,R,A,B,C,D,r,ell,max_cuts,grid_limit,tickets):
    # Cost-ordered reachability with three chunk operators B D^(k-1),
    # D^k, D^(k-1) C; no word list or alphabet^length table is formed.
    m=len(M)
    work=sum(math.comb((k if tickets is None else min(k,tickets-m))+m-1,m-1) for k in range(1,r+2))
    need(work<=grid_limit,'simplex grid exceeds --grid-limit; use --front-only for an exact word certificate')
    onset=[];inside=[];finish=[];first=None
    maxlen=1
    for k in range(1,r+2):
        if first and k>sum(t for t,_ in first):break
        maxlen=k
        for x in grid(k,m,tickets):
            b=mix(B,x);d=mix(D,x);c=mix(C,x)
            prev=eye(r)
            for _ in range(max(0,k-2)):prev=mul(prev,d)
            if k>=2 and first is None and some(mul(mul(b,prev),c)):
                first=[(k,x)]
            if k>r:continue
            y=eye(r) if k==1 else mul(prev,d)
            onset.append((k,x,mul(b,y)))
            finish.append((k,x,mul(y,c)))
            if k<r:inside.append((k,x,mul(y,d)))
    best=first;bestlen=sum(k for k,x in best) if best else math.inf
    result=[dict(allowed_changes=0,shortest=info(M,L,R,A,best) if best else None)]
    initial=Span()
    for k,x,b in onset:
        if k>=bestlen:break
        for i,u in enumerate(b):initial.include((k,[(k,x)]),u)
    states=initial
    for allowed in range(1,max_cuts+1):
        if bestlen==ell:break
        for (n,schedule),u in states.items:
            for k,x,f in finish:
                if n+k>=bestlen:break
                if any(rowmul(u,f)):
                    best=schedule+[(k,x)];bestlen=n+k;break
        result.append(dict(allowed_changes=allowed,prefix_rank=len(states.items),shortest=info(M,L,R,A,best) if best else None))
        if bestlen==ell:break
        new=list(states.items)
        for (n,schedule),u in states.items:
            for k,x,d in inside:
                if n+k+1>=bestlen:break
                new.append(((n+k,schedule+[(k,x)]),rowmul(u,d)))
        states=Span()
        for meta,u in sorted(new,key=lambda item:item[0][0]):states.include(meta,u)
    if tickets!=m:need(bestlen==ell,'universal cut bound contradicted')
    return dict(by_budget=result,least_changes=next((t['allowed_changes'] for t in result if t['shortest']),None),
                changes_at_fastest=result[-1]['allowed_changes'] if bestlen==ell else None,lattice_bound=work,largest_chunk=maxlen)

def analyze(doc,front_only=False,grid_limit=20000,tickets=None):
    M,L,R,A,B,C,D=setup(doc)
    need(tickets is None or (type(tickets)==int and tickets>=len(M)),'one or more tickets per letter required')
    h=len(R)-len(L)
    cert,b,c,d=reduce_model(A,B,C,D)
    r=cert['rank']
    model=combined(A,b,c,d)
    flags=dict(all_probability=all(matrix_is_probability(m) for m in M.values()),
               all_positive=all(x>0 for m in M.values() for row in m for x in row),
               all_doubly_stochastic=all(matrix_is_probability(m) and matrix_is_probability(transpose(m)) for m in M.values()),
               stochastic_readout=matrix_is_probability(L) and matrix_is_probability(R))
    out=dict(visible=len(L),hidden=h,effective_hidden=r,minimum_total=len(L)+r,letters=list(M),tickets=tickets,
             checks=flags,certificate=cert,realization=model,exact=(r==0))
    if not r:return out
    word,i,j,val=first_word(b,c,d)
    ell=len(word);seq=[(1,tuple(Q(a==u) for a in M)) for u in word]
    diff=info(M,L,R,A,seq)
    ranks=cut_ranks(b,c,d,ell,i,j)
    need(all(v>0 for v in ranks) and sum(ranks)<=r and number(diff['difference'][i][j])==val,'rank/witness')
    cnt=len(M)
    extra=tickets-cnt if tickets is not None else None
    guarantee=ticket_bound(r,cnt,extra)
    max_cuts=limit(ell,cnt,sum(ranks)) if extra is None or extra>=ell else min(ell-1,ticket_bound(sum(ranks),cnt,extra) or 0)
    out.update(fastest=dict(word=word,length=ell,entry=[i,j],gap=str(val),ranks=ranks,
                          budget=max_cuts,truth=diff['truth'],compressed=diff['compressed']),
               detection_bound=dict(length=r+1,changes=guarantee))
    if not front_only:out.update(audit_segments(M,L,R,A,b,c,d,r,ell,max_cuts,grid_limit,tickets))
    return out

def measure(doc,depth):
    M,L,R,A,*_=setup(doc)
    need(type(depth)==int and 1<=depth<=5000 and (len(M)==1 or depth<=24 and len(M)**depth<=200000),'invalid depth or too many words')
    ans={};states={'':L}
    for _ in range(depth):
        states={w+a:mul(v,m) for w,v in states.items() for a,m in M.items()}
        for w,v in states.items():ans[w]=show(mul(v,R))
    return dict(cap=len(R)-len(L),returns=ans)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('input',type=Path);p.add_argument('--front-only',action='store_true')
    p.add_argument('--grid-limit',type=int,default=20000);p.add_argument('--measure',type=int)
    p.add_argument('--output',type=Path);p.add_argument('--tickets',type=int,help='fixed positive integer ticket total in EACH segment')
    a=p.parse_args()
    try:
        doc=json.loads(a.input.read_bytes())
        if a.measure is not None and (a.tickets is not None or a.front_only):p.error('measurement is of pure words; do not set a ticket budget')
        result=measure(doc,a.measure) if a.measure is not None else analyze(doc,a.front_only,a.grid_limit,a.tickets)
        s=json.dumps(result,ensure_ascii=False,indent=2)+'\n'
        if a.output:
            with a.output.open('x',encoding='utf8') as f:f.write(s)
        else:print(s,end='')
    except (ValueError,ArithmeticError,TypeError,OSError) as e:p.error(str(e))
if __name__=='__main__':main()
