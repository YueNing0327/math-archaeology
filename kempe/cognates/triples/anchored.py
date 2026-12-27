"""Extra boundary: when the all-up assembly must be included."""
import argparse
import gzip
import json
if __package__:
    from . import check
else:
    import check

BEST = (0,29,215)


def jobs():
    for a,b,choices in check.groups():
        for g in (0,a,b):
            if g in choices:
                yield a,b,g


def limit(a,b,g):
    return 2020 if tuple(sorted((g,g^a,g^b))) == BEST else 1950


def verify(records,plain):
    count = best = 0
    keys = set()
    for a,b,g in jobs():
        key,n,data=next(records)
        assert list(key)==[a,b,g]
        cap=check.lag_bound(limit(a,b,g),n)
        score=check.mesh_bound(a,b,g,data,n,plain)
        assert score is not None and score<cap**2
        keys.add(tuple(sorted((g,g^a,g^b))))
        count+=1
        best+=limit(a,b,g)==2020
    assert count==len(keys)==1536 and best==1 and next(records,None) is None
    print('PASS all 1536 triples through all-up; others <1.95e-9, best <2.02e-9.')


def generate(out,verbose):
    if __package__:
        from . import search
    else:
        import search
    def attempt(a,b,g,u,target):
        if search.peak(u,a,b)*1e12>target+5:
            return None
        data=search.np.rint(u[:,:37]*check.SCALE).astype(search.np.int64).tolist()
        for n in (256,512,1024,2048,4096):
            score=check.mesh_bound(a,b,g,data,n)
            if score is None or score>=check.lag_bound(target,4096)**2:
                return None
            if score<check.lag_bound(target,n)**2:
                return [a,b,g],n,data
        return None
    for a,b,g in jobs():
        t=limit(a,b,g)
        u=search.single(a,b,g)
        rec=attempt(a,b,g,u,t)
        if not rec:
            rec=attempt(a,b,g,search.refine(a,b,g,u,stop=1.5e-9),t)
        if not rec:
            for n,k in ((123,4),(257,5),(641,6),(1025,7),(2049,8)):
                lo,hi,witness,_=search.solve(a,b,g,n,k)
                rec=attempt(a,b,g,witness,t)
                if verbose and n>123:
                    print(a,b,g,n,lo,hi,bool(rec),flush=True)
                if rec:break
        if not rec:
            raise ArithmeticError((a,b,g))
        if out:
            out.write(json.dumps(rec,separators=(',',':'))+'\n')
        yield rec


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--save')
    mode.add_argument('--check')
    parser.add_argument('--plain',action='store_true')
    parser.add_argument('--verbose',action='store_true')
    args=parser.parse_args()
    if args.check:
        with gzip.open(args.check,'rt',encoding='ascii') as source:
            verify(map(json.loads,source),args.plain)
    elif args.save:
        with gzip.open(args.save,'xt',encoding='ascii') as output:
            verify(generate(output,args.verbose),False)
    else:
        verify(generate(None,args.verbose),False)
