"""Ternary positive six-ticket lower witnesses, without expanding the tensor."""
from itertools import combinations, product
from math import prod
from pathlib import Path
from functools import lru_cache
import argparse,json,sys

HERE=Path(__file__).resolve().parent
GRID=tuple((i,j,6-i-j) for i in range(1,5) for j in range(1,6-i))
U,V=(3,2,1),(2,3,1)
BASIS=((1,0,0),(0,1,0),(0,0,1))
ABC='ABC'


def check(ok,why):
    if not ok:raise ValueError(why)


def det(u,x,y):
    return sum(u[i]*(x[(i+1)%3]*y[(i+2)%3]-y[(i+1)%3]*x[(i+2)%3]) for i in range(3))


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def gap(flip=False):
    x,y=(1,0) if flip else (0,1)
    return [('L',tuple((6 if j==var else 0)-b for j in range(3)))
            for var,b in [(x,1),(x,2),(y,1),(y,2),(x,1)]]


def factors(d):
    check(type(d)==int and d>=0,'cuts must be a nonnegative integer')
    if not d:return [('L',(1,1,1))]
    g,e=divmod(d-1,3)
    out=[('D',U)]
    for i in range(g):
        out.extend(gap(i%2))
        out.append(('D',V if i%2==0 else U))
    out.extend([('D',U)]*e)
    return out


@lru_cache(None)
def options(kind,vector):
    if kind=='L':return [(i,) for i,g in enumerate(GRID) if dot(vector,g)]
    return [(i,j) for i,g in enumerate(GRID) for j,h in enumerate(GRID) if det(vector,g,h)]


def cheapest(d):
    # A state records only the last ticket distribution of the past.
    costs={None:0};parents=[]
    for kind,t in factors(d):
        best={};route={}
        for seq in options(kind,t):
            for last,v in costs.items():
                x=v+len(seq)-1+int(last is not None and seq[0]!=last)
                if x<best.get(seq[-1],x+1):
                    best[seq[-1]]=x
                    route[seq[-1]]=(last,seq)
        parents.append(route)
        costs=best
    key=min(costs,key=costs.get)
    total=costs[key]
    chosen=[]
    for step in reversed(parents):
        key,seq=step[key]
        chosen.append(seq)
    result=[GRID[i] for seq in reversed(chosen) for i in seq]
    check(total==sum(a!=b for a,b in zip(result,result[1:])),'number of switches')
    i=0
    for kind,t in factors(d):
        if kind=='L':
            check(dot(t,result[i])!=0,'linear factor');i+=1
        else:
            check(det(t,result[i],result[i+1])!=0,'determinant factor');i+=2
    return dict(order=len(result),hidden_floor=len(result)-1+sum(k=='D' for k,x in factors(d)),
                minimum_switches=total,word=result)


def expand(d,limit=100000):
    """Obtain the exact sparse word tensor, if below the requested term budget."""
    F=factors(d)
    required=prod(3 if c=='L' else 6 for c,v in F)
    check(required<=limit,f'{required} terms would exceed --limit: omit --expand to work implicitly')
    v={'':1}
    for kind,t in F:
        if kind=='L':z=dict(zip(ABC,t))
        else:
            z={ABC[i]+ABC[j]:det(t,BASIS[i],BASIS[j]) for i,j in product(range(3),repeat=2) if i!=j}
        v={s+w:y*x for s,y in v.items() for w,x in z.items()}
    return {'alphabet':ABC,'coefficients':v,'tickets':6}


def check_grid():
    check(len(GRID)==10 and len(set(GRID))==10,'grid')
    # Any cubic vanishing at the ten points must vanish identically.
    E=[(i,j,3-i-j) for i in range(4) for j in range(4-i)]
    M=[[prod(u**a for u,a in zip(g,k)) for k in E] for g in GRID]
    for j in range(10):
        k=next(i for i in range(j,10) if M[i][j])
        M[j],M[k]=M[k],M[j]
        v=M[j]
        for i in range(j+1,10):
            r=M[i]
            M[i]=[v[j]*a-r[j]*b for a,b in zip(r,v)]
    # Check all four consecutive windows, not only middle windows.
    for flip in [False,True]:
        left,right=(V,U) if flip else (U,V)
        Z=gap(flip)
        for g in GRID:
            tests=[g!=left]+[dot(t,g)!=0 for k,t in Z]+[g!=right]
            for k in range(4):
                check(not all(tests[k:k+4]),'unexpected monochromatic window')


def verify():
    sys.path.insert(0,str(HERE))
    import switches
    check_grid()
    records=[]
    for d in range(61):
        result=cheapest(d)
        check(result['minimum_switches']==d and result['hidden_floor']==(8*d)//3,'profile')
        if d<=4:
            doc=expand(d)
            actual=switches.solve(doc)
            check(result['hidden_floor']==actual['hidden_floor'] and actual['ticketed']['cuts']==d,'unfolding')
            records.append(dict(cuts=d,order=result['order'],terms=len(doc['coefficients']),
                                hidden_floor=result['hidden_floor'],continuous_cuts=actual['cuts']))
    return dict(grid_points=len(GRID),cubic_rank=10,windows=80,compact_runs=61,full_sparse=records,
                first_gap=cheapest(4))


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    group=ap.add_mutually_exclusive_group(required=True)
    group.add_argument('--verify',action='store_true')
    group.add_argument('--cuts',type=int)
    ap.add_argument('--expand',action='store_true')
    ap.add_argument('--limit',type=int,default=100000)
    a=ap.parse_args()
    try:
        if a.verify:
            check(not a.expand,'--expand requires --cuts')
            out=verify()
        else:out=expand(a.cuts,a.limit) if a.expand else cheapest(a.cuts)
        print(json.dumps(out,indent=2))
    except ValueError as exc:ap.error(str(exc))
