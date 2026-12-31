"""Find and verify equal-entropy binary tables, with optional equality of second moments."""
import argparse,json,sys,math
from pathlib import Path
from fractions import Fraction
from functools import lru_cache
from collections import Counter
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'decoder'))
from margin import simplex

@lru_cache(None)
def exponents(n):
    # Coefficients of n log n over logs of primes (zero contributes nothing).
    x=n;k=2;row=Counter()
    while x>1:
        while x%k==0:
            row[k]+=n
            x//=k
        k+=1
    return row

def audit(records,t):
    if type(t)!=int or not 1<=t<=10000:raise ValueError('positive integral step required')
    left=Counter();right=Counter()
    N=E=L=R=m=0
    for a,b,r in records:
        if not all(type(x)==int and x>=0 for x in (a,b,r)) or not r or max(a,b)>10000:raise ValueError('bad row type')
        m+=r
        N+=(a+b+t)*r;E+=(a-b)*r*2*t
        L+=max(a,b+t)*r;R+=max(a+t,b)*r
        for side,x,y in ((left,a,b+t),(right,a+t,b)):
            for k in [x,y]:
                for prime,val in exponents(k).items():side[prime]+=r*val
    if not m or left!=right:raise ValueError('unequal entropy or zero mass')
    return dict(row_count=m,mass=N,hits=[L,R],gap=str(Fraction(abs(L-R),N)),
                second_moment_difference=E,common_product_powers=sorted(left.items()))

def fill(records,t,bits):
    n=sum(row[2] for row in records)
    if not 0<=bits<=100 or n>1<<bits:raise ValueError('not enough binary keys')
    q,r=divmod(1<<bits,n)
    return [[x,y,m*q] for x,y,m in records]+([[0,0,r]] if r else [])

def search(t,cap,equal_energy=True):
    if not (1<=t<=18 and t<=cap<=60):raise ValueError('use 1<=step<=18 and step<=cap<=60')
    cells=[(a,b) for a in range(cap+1) for b in range(cap+1) if a!=b]
    primes=sorted(set().union(*(exponents(x) for x in range(cap+t+1))))
    v=[[exponents(a+t)[p]+exponents(b)[p]-exponents(a)[p]-exponents(b+t)[p] for a,b in cells] for p in primes]
    if equal_energy:v.append([a-b for a,b in cells])
    gain=[max(a+t,b)-max(a,b+t) for a,b in cells]
    A=[[a+b+t for a,b in cells]+[1]]
    for row in v:A.extend([row+[0],[-x for x in row]+[0]])
    z,d,sol,dual,count=simplex(A,gain,5000)
    if z<=0:return dict(best_gap='0',rows=[])
    used=[(x,y,sol[i]) for i,(x,y) in enumerate(cells) if sol.get(i)]
    g=math.gcd(*(p[2] for p in used))
    records=[[x,y,w//g] for x,y,w in used]
    ans=audit(records,t)
    if Fraction(ans['gap'])!=Fraction(z,d) or (equal_energy and ans['second_moment_difference']):raise ArithmeticError('primal')
    # Independent direct inequality per possible row. These coefficients
    # annihilate on any histogram satisfying the supplied constraints.
    price=[dual.get(len(cells)+1+2*i,0)-dual.get(len(cells)+2+2*i,0) for i in range(len(v))]
    if any(d*gain[i]>z*(a+b+t)+sum(p*r[i] for p,r in zip(price,v)) for i,(a,b) in enumerate(cells)):
        raise ArithmeticError('dual')
    return dict(step=t,cap=cap,equal_energy=equal_energy,rows=records,best_gap=ans['gap'],
                proof=dict(z=z,d=d,primes=primes,prices=price),audit=ans)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--step',type=int,default=2);ap.add_argument('--cap',type=int,default=12)
    ap.add_argument('--keys',type=int,default=None,help='number of binary input coordinates for a padded witness')
    ap.add_argument('--entropy-only',action='store_true')
    opt=ap.parse_args()
    ans=search(opt.step,opt.cap,not opt.entropy_only)
    if opt.keys is not None and ans['rows']:
        r=fill(ans['rows'],opt.step,opt.keys)
        ans.update(binary_rows=r,binary_audit=audit(r,opt.step))
    print(json.dumps(ans,indent=2))
