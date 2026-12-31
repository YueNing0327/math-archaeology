"""Check the primal and dual witnesses, plus independent exhaustive small searches."""
from pathlib import Path
from itertools import combinations,product
import argparse,json,random,sys
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root))

def need(ok):
    if not ok:raise ValueError('wrong certificate')


def table(doc):
    if 'tables' in doc:
        t=doc['tables']
        return {(i,j):(u,v) for i,(a,b) in enumerate(zip(t[0],t[-1]))
                for j,(u,v) in enumerate(zip(a,b))}
    u,v=doc['forms'][0],doc['forms'][-1]
    return {(i,j):(x*u[0]+y*u[1],x*v[0]+y*v[1])
            for i,x in enumerate(doc['left']) for j,y in enumerate(doc['right'])}


def verify(doc,sol):
    T=table(doc)
    rows=sol['chosen']
    A=set();B=set()
    for r in rows:
        x,y=T[tuple(r['cell'])]
        need([x,y]==r['values'])
        A.add(x);B.add(y)
    c,d=map(set,[sol['cover']['first'],sol['cover']['second']])
    need(len(rows)==len(A)==len(B)==sol['optimum']==len(c)+len(d))
    need(all(x in c or y in d for x,y in T.values()))
    return len(rows)


def brute(doc):
    # Try all subsets, stopping a branch at its first conflicting pair.
    values=list(table(doc).values())
    def visit(i,xs,ys):
        if i==len(values):return len(xs)
        u,v=values[i]
        k=visit(i+1,xs,ys)
        if u not in xs and v not in ys:
            k=max(k,visit(i+1,xs|{u},ys|{v}))
        return k
    return visit(0,set(),set())


def tests():
    import readout
    counts={}
    def trial(kind,doc,full=True,expect=None):
        a=readout.solve(doc)
        v=verify(doc,a)
        if full:need(v==brute(doc))
        if expect is not None:need(v==a['monotone_floor']==expect)
        counts[kind]=counts.get(kind,0)+1

    # Every pair of binary-valued maps on six points, including constant maps.
    def grid(z):return [list(z[:3]),list(z[3:])]
    for t in product(range(2),repeat=12):
        trial('all_binary_2x3',dict(tables=[grid(t[:6]),grid(t[6:])]))
    # Every distinct nonempty subset of four labels, mixed signs and slopes.
    subsets=[list(y) for m in range(1,5) for y in combinations([-2,-1,0,2],m)]
    forms=[[1,1],[1,-1],[2,1],[1,-2]]
    for x,y in product(subsets,repeat=2):
        for a,b in product(forms,repeat=2):
            trial('linear',dict(left=x,right=y,forms=[a,b]))
        trial('sum',dict(left=x,right=y,forms=[[1,1]]),expect=None)
    rng=random.Random(225)
    for i in range(240):
        m,n=rng.randrange(1,5),rng.randrange(1,5)
        X=[rng.randrange(-3,4) for _ in range(m)]
        Y=[rng.randrange(-3,4) for _ in range(n)]
        trial('repeated_and_axes',dict(left=X,right=Y,forms=[
            [rng.randrange(-3,4),rng.randrange(-3,4)] for _ in range(2)]))
    for m,n in product(range(1,31),repeat=2):
        for same in (False,True):
            trial('sharp',readout.family(m,n,same),False,
                  m+n-(1 if same or min(m,n)==1 else 2))
    for d in [None,{},dict(tables=[]),dict(tables=[[[1]],[[1,2]]]),
              dict(tables=[[[False]]]),dict(tables=[[[1],[1,2]]]),
              dict(left=[],right=[0],forms=[[1,1]]),dict(left=[0],right=[0],forms=[])]:
        try:readout.solve(d)
        except ValueError:counts['rejected']=counts.get('rejected',0)+1
        else:raise ValueError('malformed input accepted')
    doc=json.loads((root/'example.json').read_bytes())
    ans=readout.solve(doc)
    need(verify(doc,ans)==5==brute(doc))
    return dict(counts=counts,passed=True,example=ans)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--check',nargs=2,type=Path,metavar=('INPUT','CERTIFICATE'))
    args=ap.parse_args()
    if args.check:
        print(verify(*(json.loads(p.read_bytes()) for p in args.check)))
    else:print(json.dumps(tests(),indent=2))
