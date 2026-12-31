"""Check whole families against raw erasure masks; not a proof for unbounded n."""
import json
from itertools import combinations
from depth import report


def check(cond, *details):
    if not cond:
        raise ValueError(details)


def check_example(n, t):
    r = report(n,t)
    h = r['concepts']
    table = r['table']
    # Build direct row coverage: a retained coordinate set D exposes any chosen singleton in D.
    bad = set()
    tested = 0
    for mask in range(1<<n):
        pos = [i for i in range(n) if (mask >> i)&1]
        observed = {''.join(v[i] for i in pos) for v in h}
        resolved = {''.join(v[i] for i in pos) for m,v in table.items()
                    if all(b=='?' or (i in pos and v[i]==b) for i,b in enumerate(m))}
        tested += len(observed)
        bad.update((mask,s) for s in observed-resolved)
    if t is not None:
        p = n-t
        # Explicitly count all possible singleton sources using the last block.
        # They live on exactly the zero-prefix face, forcing every decoder to miss it.
        src = {z for x,y in combinations(h,2) if x[:p]==y[:p] and
               sum(a!=b for a,b in zip(x,y))==1 for z in (x,y)}
        check(len(src)==2*t and src=={x for x in h if x[:p]=='0'*p},n,t,src)
        check(tested==(n+1)*2**n+2**p-(p+1)*2**t-p*p,n,t,tested)
        predicted = {(m,'0'*m.bit_count()) for m in range(1<<p) if m.bit_count()>=2}
        check(bad==predicted and min(n-m.bit_count() for m,_ in bad)==t,n,t,bad)
        check([c['missed'] for c in r['closures']]==['0'*p+'?'*t],n,t,r['closures'])
    else:
        check(not bad,n,bad)
        root = r['root']
        check(all(sum(a!=b for a,b in zip(x,root))>=2 for x in h if x!=root),n,root)
        check(len(r['closures'])==1 and r['closures'][0]['reached_root'],n,r['closures'])
        if n>=5:
            # Underlying induced cycle: its two uniform directions are the only local layouts.
            check(all(sum(sum(a!=b for a,b in zip(x,y))==1 for y in h)==2 for x in h if x!=root),n,h)
    return {'n':n,'t':t,'distinct_samples':tested,'misses':len(bad)}


if __name__=='__main__':
    checks = [check_example(n,t) for n in range(4,12) for t in [None,*range(2,n-1)]]
    print(json.dumps({'instances':len(checks),'rows':sum(c['distinct_samples'] for c in checks),
                      'cases':checks},indent=2))
