"""Universal menus of time cuts for exact black-box coarse-graining tests."""
from __future__ import annotations
from itertools import combinations
from functools import lru_cache
from math import comb
from pathlib import Path
import sys,json,argparse
sys.path.insert(0,str(Path(__file__).resolve().parent))
from factory import system
from observe import need

def hard_sets(h,m,limit=90000):
    """Bit i-1 means we may change the mixture after step i."""
    need(type(h)==int and 0<=h<=200 and type(m)==int and m>=1,'hidden 0..200, alphabet positive')
    if h==0:return {}
    out={}
    def visit(previous,mask,run,penalty):
        if len(out)>=limit:raise ValueError('pattern budget exhausted')
        out[mask]=max(1,previous+penalty)
        if m==1:return
        for new in range(previous+1,h-penalty):
            length=run+1 if new==previous+1 else 1
            if length>=m:continue
            cost=penalty+(1<<length)-1
            if new+cost<=h:visit(new,mask|1<<(new-1),length,cost)
    visit(0,0,0,0)
    return out

def maximal(family,h):
    return [mask for mask in family if not any((mask|j) in family for j in (1<<i for i in range(max(0,h-1))) if not j&mask)]

def listing(x):return [j+1 for j in range(x.bit_length()) if (x>>j)&1]

def blocks(mask):
    parts=[1]
    for i in range(max(1,mask.bit_length())):
        if mask>>i&1:parts[-1]+=1
        else:parts.append(1)
    return parts

def mask_of(calendar,h):
    need(type(calendar)==list and all(type(i)==int and 1<=i<=h for i in calendar) and len(calendar)==len(set(calendar)),
         'calendar must be a list of distinct cuts in 1..h')
    return sum(1<<(i-1) for i in calendar)

def audit(h,m,calendars,emit=False):
    need(type(calendars)==list,'provide a list of calendars')
    F=hard_sets(h,m)
    chosen=[mask_of(c,h) for c in calendars]
    missing=[t for t in F if not any(t&s==t for s in chosen)]
    out=dict(covers_all=not missing,missing_count=len(missing),calendars=calendars)
    if missing:
        t=min(missing,key=lambda mask:(F[mask],mask.bit_count(),mask))
        out.update(needed=listing(t),order=max(2,t.bit_length()+1),necessary_hidden=F[t],blocks=blocks(t))
        if emit:out['counterexample']=system([blocks(t)],hidden=h,letters=m)
    return out

def plan(h,m,k,state_limit=100000):
    need(type(k)==int and k>=0,'nonnegative change count required')
    F=hard_sets(h,m)
    tasks=sorted(maximal(F,h),key=lambda x:(-x.bit_count(),x))
    cap=max(map(int.bit_count,tasks),default=0)
    result=dict(hidden=h,letters=m,max_changes=k,depth=h+1,necessary_changes=cap,
                hard_patterns=len(F),maximal_patterns=[listing(t) for t in tasks])
    if k<cap:
        t=tasks[0]
        return dict(**result,status='impossible',needed=listing(t),blocks=blocks(t))
    if not tasks:return dict(**result,status='optimal',count=0,calendars=[])
    n=0 if m==1 else h-1
    if k>=n:return dict(**result,status='optimal',count=1,calendars=[list(range(1,n+1))])
    need(comb(n,k)*len(tasks)<=20000000,'menu candidate budget exceeded; use --check for a proposed menu')
    candidates={}
    for seq in combinations(range(n),k):
        S=sum(1<<i for i in seq)
        cover=sum(1<<j for j,t in enumerate(tasks) if t&S==t)
        if cover:candidates.setdefault(cover,S)
    indices=[[] for _ in tasks]
    for cov in candidates:
        for j in listing(cov):indices[j-1].append(cov)
    full=(1<<len(tasks))-1
    def greedy(x):
        ans=[]
        while x:
            pick=max(candidates,key=lambda c:(c&x).bit_count())
            ans.append(pick);x&=~pick
        return tuple(ans)
    def bound(x):
        if not x:return 0
        # Pairwise-incompatible required patterns are an exact lower-bound certificate.
        used=x;count=0
        while used:
            j=(used&-used).bit_length()-1;count+=1
            for a in indices[j]:used&=~a
        capacity=max((c&x).bit_count() for c in candidates)
        return max(count,(x.bit_count()+capacity-1)//capacity)
    nodes=0
    class Exhausted(Exception):pass
    @lru_cache(100000)
    def solve(x):
        nonlocal nodes
        if not x:return ()
        nodes+=1
        if nodes>state_limit:raise Exhausted
        j=min((i-1 for i in listing(x)),key=lambda u:len(indices[u]))
        opts=sorted(indices[j],key=lambda a:-(x&a).bit_count())
        best=greedy(x);low=bound(x)
        for a in opts:
            if len(best)==low:break
            nxt=x&~a
            if 1+bound(nxt)>=len(best):continue
            sub=solve(nxt)
            if 1+len(sub)<len(best):best=(a,)+sub
        return best
    try:
        ans=solve(full)
        status='optimal'
    except Exhausted:
        ans=greedy(full);status='bounded'
    calendars=[listing(candidates[z]) for z in ans]
    need(audit(h,m,calendars)['covers_all'],'internal coverage failure')
    return dict(**result,status=status,count=len(ans),lower=len(ans) if status=='optimal' else bound(full),
                search_nodes=nodes,calendars=calendars)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('h',type=int);p.add_argument('m',type=int)
    p.add_argument('k',nargs='?',type=int);p.add_argument('--check',type=json.loads,help='array of arrays of change times')
    p.add_argument('--emit',action='store_true',help='print only a blind positive model, if one exists')
    p.add_argument('--nodes',type=int,default=100000)
    a=p.parse_args()
    try:
        if a.check is None:
            need(a.k is not None,'supply a switch budget or --check')
            out=plan(a.h,a.m,a.k,a.nodes)
            if a.emit:
                need(out['status']=='impossible','some universal menu exists')
                out=system([out['blocks']],hidden=a.h,letters=a.m)
        else:
            need(a.k is None,'--check inspects a supplied menu; omit k')
            out=audit(a.h,a.m,a.check,a.emit)
            if a.emit:
                need(not out['covers_all'],'menu is sufficient')
                out=out['counterexample']
        print(json.dumps(out,indent=2))
    except (ValueError,TypeError) as ex:p.error(str(ex))
if __name__=='__main__':main()
