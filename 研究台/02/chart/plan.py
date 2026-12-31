"""Minimum fixed schedules to test square-zero combinations in characteristic 2.
All vertex labels in the JSON interface are zero-based. Python 3.10+, stdlib only.
"""
from __future__ import annotations
import argparse
import collections
import itertools
import json
import math
from pathlib import Path


def check(ok, message):
    if not ok:
        raise ValueError(message)


def natural(v):
    return type(v) is int and v >= 0


def price(n, zeros=0, lost=0, flips=0):
    check(all(map(natural, [n, zeros, lost, flips])), 'nonnegative integers required')
    check(zeros <= n, 'zeros must not exceed n')
    z = min(zeros, max(0,n-2))
    t = lost+2*flips
    d = t+1
    ans = dict(n=n,zeros=zeros,effective_zeros=z,lost=lost,flips=flips,d=d)
    if n<=1:
        return dict(ans,layers=0,connectivity=0,minimum=0,lower_degree=0,
                    method='vacuous',without_repetition=True)
    q, r = divmod(t,n-1-z)
    k = z+r+1
    lower = q*(n-1)+k
    tree = k==1 and q==0
    minimum = n-1 if tree else (n*lower+1)//2
    return dict(ans,layers=q,connectivity=k,minimum=minimum,lower_degree=lower,
                method=('star' if tree else 'edge_cover' if k==1 else
                        'cycle_power' if k%2==0 else 'cycle_power_and_chords'),
                without_repetition=q==0)


def plan(n,zeros=0,lost=0,flips=0,*,edge_limit=200000):
    d = price(n,zeros,lost,flips)
    k,q = d['connectivity'],d['layers']
    if n<=1:
        return dict(d,edges=[])
    estimate = n*(n-1)//2 if q else d['minimum']
    check(estimate<=edge_limit,'too many edges; use price or increase edge_limit')
    counts = collections.Counter()
    def edge(i,j):
        check(i!=j,'loop')
        counts[tuple(sorted((i,j)))] += 1
    if q:
        for i,j in itertools.combinations(range(n),2):
            counts[i,j]=q
    if k==1:
        if not q:
            for j in range(1,n):
                edge(0,j)
        else:
            for i in range(0,n,2):
                edge(i,(i+1)%n)
    else:
        for i in range(n):
            for j in range(1,k//2+1):
                edge(i,(i+j)%n)
        if k%2:
            for i in range((n+1)//2):
                edge(i,i+n//2)
    if sum(counts.values())!=d['minimum']:
        raise ArithmeticError('cost mismatch')
    return dict(d,edges=[[u,v,w] for (u,v),w in sorted(counts.items())])


def cut(adj,live):
    """Stoer-Wagner phases. Return one side of a minimum cut, never the empty side."""
    weights={i:{j:adj[i].get(j,0) for j in live if j!=i} for i in live}
    bags={i:{i} for i in live}
    best=None
    while len(weights)>1:
        key={i:0 for i in weights}
        last=None
        while key:
            v=max(key,key=key.get)
            val=key.pop(v)
            if not key:
                if best is None or val < best[0]:
                    best=(val,bags[v].copy())
                bags[last].update(bags.pop(v))
                for i in weights:
                    if i not in (v,last):
                        weights[i][last] += weights[i][v]
                        weights[last][i] = weights[i][last]
                        del weights[i][v]
                del weights[last][v]
                del weights[v]
                break
            for i in key:
                key[i]+=weights[v][i]
            last=v
    return best


def audit(n,edges,zeros=0,lost=0,flips=0,*,work_limit=20000000):
    """Test a given schedule when up to 'zeros' matrices may be zero.
    Reading locations are known. Positive reports only tell zero from nonzero.
    """
    bounds=price(n,zeros,lost,flips)
    z=bounds['effective_zeros']; target=bounds['d']
    check(n<=20000,'too many vertices for an explicit audit')
    check(type(edges) is list,'edges must be an array')
    adj=[collections.Counter() for _ in range(n)]
    total=0
    for row in edges:
        check(isinstance(row,(list,tuple)) and len(row) in (2,3) and all(map(natural,row)),
              'expected [u,v] or [u,v,multiplicity] with integer entries')
        u,v=row[:2];w=row[2] if len(row)==3 else 1
        check(u<n and v<n and u!=v and w,'bad endpoints or multiplicity')
        adj[u][v]+=w
        adj[v][u]+=w
        total+=w
    out=dict(bounds,observations=total)
    if n<2:
        return dict(out,guaranteed=True,minimum_cut=None,reason='at most one vertex')
    cases=math.comb(n,z)
    check(cases*((n-z)**3+n)<=work_limit,'audit work limit; no verdict')
    best=None
    done=0
    for gone in itertools.combinations(range(n),z):
        zero=set(gone)
        live=[i for i in range(n) if i not in zero]
        width,side=cut(adj,live)
        done+=1
        if best is None or width<best[0]:
            best=(width,sorted(side),sorted(set(live)-side),sorted(zero))
            if width==0:
                break
    width,U,V,Z=best
    cross=[(u,v,adj[u][v]) for u in U for v in V if adj[u][v]]
    check(sum(w for _,_,w in cross)==width,'cut witness failed')
    out.update(minimum_cut=width,guaranteed=width>=target,
               supports_tested=done,supports_possible=cases,worst_zero=Z,
               side_U=U,side_V=V,margin=width-target)
    if width<target:
        # Good: same matrix X on U,V. Bad: X on U, Y on V.
        # In both transcripts erase up to lost crossing reports. Allocate the
        # rest between faking positives in good and hiding positives in bad.
        delay=min(lost,width)
        fake=min(flips,width-delay)
        out['ambiguity']={'erased':delay,'false_positives_good':fake,
                         'false_negatives_bad':width-delay-fake,'crossing':[]}
        for u,v,w in cross:
            a=min(w,delay);delay-=a
            b=min(w-a,fake);fake-=b
            out['ambiguity']['crossing'].append(dict(u=u,v=v,weight=w,
                    erased=a,positive=b,negative=w-a-b))
    return out


def report(doc,work_limit=20000000):
    check(type(doc) is dict and {'n','edges'}<=set(doc),'n and edges required')
    keys=['n','edges','zeros','lost','flips']
    check(set(doc)<=set(keys) | {'layers','connectivity','minimum','without_repetition',
                                'effective_zeros','d','lower_degree','method'},
          'unexpected schedule fields')
    return audit(**{k:doc[k] for k in keys if k in doc},work_limit=work_limit)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    sub=p.add_subparsers(dest='command',required=True)
    for k in ['price','plan']:
        q=sub.add_parser(k)
        q.add_argument('n',type=int)
        for v in ['zeros','lost','flips']:
            q.add_argument('--'+v,type=int,default=0)
        if k=='plan':q.add_argument('--edge-limit',type=int,default=200000)
    a=sub.add_parser('audit')
    a.add_argument('file',type=Path);a.add_argument('--work-limit',type=int,default=20000000)
    args=vars(p.parse_args());command=args.pop('command')
    try:
        if command=='audit':answer=report(json.loads(args.pop('file').read_bytes()),**args)
        else:answer=(plan if command=='plan' else price)(**args)
        print(json.dumps(answer,indent=2))
    except (ValueError,OSError) as exc:p.error(str(exc))

if __name__=='__main__':main()
