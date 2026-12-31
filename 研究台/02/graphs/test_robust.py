"""Independent verification by exhaustive read-subset comparisons and fault injection."""
from pathlib import Path
from itertools import combinations,product
from collections import Counter
import argparse,hashlib,json,sys,random
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root))
from test_graphs import space, valid, mask
import robust

def verify(gln=None):
    rng=random.Random(8017)
    sizes=[(2,2,1),(2,4,2),(3,3,1),(3,3,2),(4,3,1),(4,4,1),(4,4,2),(4,4,3)]
    sizes=[v for v in sizes if v[0]*v[2]%v[1]==0]
    count=Counter();report={}
    if gln:
        sys.path.insert(0,str(gln.resolve()))
        from round27.flip import flip
        report['gln_sources']={f:hashlib.sha256((gln/f).read_bytes()).hexdigest() for f in ['round27/flip/flip.py','round27/transport/transport.py']}
    for m,n,r in sizes:
        rows,bins=space(m,n)
        c=m*r//n;M=bins[(r,)*m+(c,)*n]
        diff={x^y for x,y in combinations(M,2)}
        allowed={d:[] for d in range(1,6)}
        for read in range(1<<(m*n)):
            distance=min((read&z).bit_count() for z in diff)
            for d in range(1,distance+1):allowed[d].append(read)
        count['masks']+=1<<(m*n)
        for e,b in [(0,0),(0,1),(0,2),(1,0),(0,3),(1,1),(2,0)]:
            d=1+2*e+b
            P=[[1]*n for _ in range(m)]
            measure=robust.plan(P,r,e,b)
            if d>4:
                valid(not allowed[d] and measure['status']=='impossible' and robust.unit_count(m,n,r,e,b) is None,'impossible')
                count['impossible']+=1
                continue
            optimal=min(s.bit_count() for s in allowed[d])
            valid(measure['cost']==robust.unit_count(m,n,r,e,b)==optimal,'unit cost')
            count['unit']+=1
            tests=[P,[[i+j for j in range(n)] for i in range(m)]]
            tests.extend([[[rng.randrange(9) for _ in range(n)] for _ in range(m)] for i in range(6)])
            for costs in tests:
                C=robust.plan(costs,r,e,b)
                a=sum(costs,[])
                valid(mask(C['read'],n) in allowed[d],'feasibility')
                opt=min(sum(v for i,v in enumerate(a) if s>>i&1) for s in allowed[d])
                valid(opt==C['cost'],'cost')
                count['weighted']+=1
                if gln and m*n<=9 and costs in tests[:2]:
                    ans=flip.solve(dict(rows=[r]*m,cols=[c]*n,hi=[[1]*n for _ in range(m)],errors=e,missing=b,costs=costs))
                    valid(ans['status']=='ok' and ans['cost']==opt and ans['cycles']==ans['realizable'],'M221')
                    count['M221']+=1
            if m*n<=9:
                for x in M:
                    t=list(rows(x));R=measure['read']
                    for missing in combinations(range(len(R)),b):
                        for errors in combinations(set(range(len(R)))-set(missing),e):
                            obs=[None if k in missing else int(t[i][j])^int(k in errors) for k,(i,j) in enumerate(R)]
                            A=robust.recover(P,r,obs,e,b)
                            valid(A['status']=='recovered' and A['table']==t,'decoder')
                            count['decoder']+=1
    report['checks']=dict(count)
    return report

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--gln',type=Path)
    print(json.dumps(verify(p.parse_args().gln),indent=2))
