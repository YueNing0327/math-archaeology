"""Verified angular correction on supports of size at most seven.
The decimal operations only propose a near-orthonormal basis; all checks
including the Gram error bound and covering test are integer/rational.
"""

from decimal import Decimal as Dec, getcontext
from math import comb
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from positive_curve import D,K,indices,require,stencil,root,decimal,rest,Q,dot
Z=10**19
U=10**12
F=10**29
getcontext().prec=70
def getframe(extra):
    # Construct candidate near-orthonormal columns. No reliance on Decimal accuracy.
    nodes=list(dict.fromkeys([*indices,*extra]))
    g=[[Dec(K[i][j])/D for i in nodes] for j in nodes]
    h=[{indices[i],indices[i+1]} for i in range(7)]+[{v} for v in extra]
    B=[]
    for row in h:
        a=[Dec(int(i in row)) for i in nodes]
        for c in B:
            t=dot(a,[dot(x,c) for x in g])
            a=[v-t*u for v,u in zip(a,c)]
        t=dot(a,[dot(x,a) for x in g]).sqrt()
        B.append([v/t for v in a])
    B=[[int(v*F) for v in row] for row in B]
    # Keep the first seven vectors exactly in the adjacent-sum span after
    # rounding. Its coefficient equation is a0-a1+a2-...-a7=0.
    require(nodes[:8]==list(indices))
    for v in B[:7]:
        v[7]=sum((-1)**j*v[j] for j in range(7))
        require(not any(v[8:]) and not sum((-1)**j*v[j] for j in range(8)))
    return nodes,B

def frame(extra):
    nodes,B=getframe(extra)
    data=[[K[i][j] for i in nodes] for j in range(129)]
    r=[[dot(row,col) for col in B] for row in data]
    nn=len(B)
    sizes=[sum(map(abs,row)) for row in B]
    require(max(sizes)<=F*10**8 and nn<=18 and D==Z*Z)
    for i,row in enumerate(B):
        err=0
        for j in range(nn):
            value=dot(row,[r[k][j] for k in nodes])
            err+=abs(value-int(i==j)*D*F**2)+2*sizes[i]*sizes[j]
        require(10**18*err<D*F**2)
    return [[v//(F*Z) for v in row] for row in r]

EXTRA=(52,41,87,110,20,64)
def eval_rows(r):
    rows=[]
    for k in range(128):
        p,controls=stencil(k,129)
        require(controls[3]==[18*int(j==k+1-p) for j in range(4)])
        for a in controls[:3]:
            require(sum(map(abs,a))<=36)
            v=[dot(a,col) for col in zip(*r[p:p+4])]
            v2=sum(a[i]*a[j]*K[p+i][p+j] for i in range(4) for j in range(4))
            rows.append((v[:7],v[7:],v2-dot(v[:7],v[:7])))
    v=[x*18 for x in r[-1]]
    rows.append((v[:7],v[7:],K[-1][-1]*324-dot(v[:7],v[:7])))
    return rows


def test(C,row):
    x,y,n=row
    t=n*U*U
    for (a,b,c,d,e,f,g),jk in zip(C,y):
        p=a*x[0]+b*x[1]+c*x[2]+d*x[3]+e*x[4]+f*x[5]+g*x[6]
        t+=p*(p-2*U*jk)
    return t


def check(C,mask,controls,limit):
    require(len(C)==len(EXTRA) and all(len(row)==7 for row in C))
    require(sum(v*v for row in C for v in row)*10000 <= 86**2*U*U)
    ok=0
    last=-1
    while mask:
        p=mask&-mask
        k=p.bit_length()-1
        mask-=p
        for i in range(max(6*k,last+1),6*k+7):
            if test(C,controls[i])>limit:break
            last=i
        else:
            ok|=p
    return ok


def allowance():
    eps=Q(990,10**6)
    return int(((eps-2*rest)**2-Q(1,10**12))*324*D*U*U)

from itertools import combinations

def all_covered(masks):
    # Triple numbers increase as the least of the three indices decreases.
    # For prefix i<j<k<l, allowed suffix triples occupy exactly the low
    # binom(63-l,3) bits. Each mask covers certain prefixes and triples.
    masks=sorted(masks,key=int.bit_count,reverse=True)
    cells=[sum(1<<j for j,m in enumerate(masks) if (m>>i)&1) for i in range(64)]
    all_bits=(1<<comb(64,3))-1
    singles=[0]*64
    for bit,(i,j,k) in enumerate(reversed(list(combinations(range(64),3)))):
        v=1<<bit
        singles[i]|=v
        singles[j]|=v
        singles[k]|=v
    holes=[]
    for m in masks:
        z=all_bits
        for i in range(64):
            if not (m>>i)&1:z&=~singles[i]
        holes.append(all_bits^z)
    masks_needed=[(1<<comb(63-i,3))-1 for i in range(61)]
    total=0
    for i,j,k in combinations(range(60),3):
        caps=cells[i]&cells[j]&cells[k]
        for l in range(k+1,61):
            p=caps&cells[l]
            needed=masks_needed[l]
            while needed and p:
                a=p&-p
                needed&=holes[a.bit_length()-1]
                p-=a
            if needed:
                raise ValueError((i,j,k,l,(needed&-needed).bit_length()-1))
            total+=comb(63-l,3)
    require(total==comb(64,7))
    print('All seven-bin choices covered:',total)

def main():
    from positive_curve import indices,projection,adjacent,positive_frame,discrepancy
    eta=discrepancy(positive_frame())
    delta=projection(indices,adjacent(8),0,128)
    d=Q(1274,10**6)
    eps=Q(990,10**6)
    rho=Q(86,100)
    require(eps<d and delta<d and 2*rest<eps)
    require(eps+rho*(d*d-eps*eps)/(2*eps)<=d)
    print('Projection error <=',decimal(delta,True))
    print('Perturbation <=',decimal(eta,True))
    coords=frame(EXTRA)
    controls=eval_rows(coords)
    require(len(controls)==385)
    import json
    path=Path(__file__).resolve().with_name('angular_windows.json')
    data=json.loads(path.read_text(encoding='utf8'))
    masks=[]
    limit=allowance()
    for m,C in data:
        require(type(m)==int and 0<m<2**64)
        require(all(type(z)==int for row in C for z in row))
        require(check(C,m,controls,limit)==m)
        masks.append(m)
    print('Verified templates:',len(data))
    print('Accepted bins including overlaps:',sum(m.bit_count() for m in masks))
    all_covered(masks)
    print('Loss on a support of at most seven sites <=',decimal(eps,True))
    print('Loss with at most seven sign runs <=',decimal(eps+2*eta,True))
    require(eps+2*eta<Q(998,10**6))
    print('Certified: loss < 0.000998 < 0.001 for at most seven sign runs.')


if __name__=='__main__':
    main()
