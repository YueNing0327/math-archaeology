"""True projection distances for short supports. Standard library; integer checks.
The proof uses a selected rank-six subspace, not a mixture of projectors.
"""
from fractions import Fraction as Q
from pathlib import Path
import json
from math import isqrt
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from verify_secants import G, D, M, dot, products, stencil, decimal, rest, require

S=10**13
H=S*S*D
UNIT=10**16
TARGET=Q(790,10**6)
require(M==128 and D==10**38 and rest==Q(540*3,2*24*128**4))

CUBIC=[]
for cell in range(M):
    h,rows=stencil(cell,M+1)
    require(len(rows)==4 and 0<=h<=M-3)
    for c in rows:
        require(len(c)==4 and sum(c)==18)
        g=dot(c,[dot(c,row[h:h+4]) for row in G[h:h+4]])
        CUBIC.append((h,c,g))


def distances(nodes,first,width,rank,coeff):
    # For each cubic control u, use an explicit point in the span.
    # The integer x is only a proposal; no orthogonality assumption.
    require(len(coeff)==rank and all(len(r)==len(nodes) for r in coeff))
    require(all(type(b)==int for r in coeff for b in r))
    size=[sum(map(abs,r)) for r in coeff]
    inner=products([[r[j] for j in nodes] for r in G],coeff)
    gram=products(coeff,list(zip(*(inner[j] for j in nodes))))
    for h,c,g in CUBIC[4*first:4*(first+width)]:
        x=[dot(c,r) for r in zip(*inner[h:h+4])]
        mass=H*sum(map(abs,c))+dot(list(map(abs,x)),size)
        sq=H*H*g-2*H*dot(x,x)+dot(x,[dot(x,r) for r in gram])+2*mass*mass
        require(sq>=0)
        yield isqrt(UNIT**2*sq//(D*(18*H)**2))+1


def validate(nodes,rows,width,rank):
    require(len(rows)==129-width)
    summary=[]
    for first,trial in enumerate(rows):
        require(trial and all(type(w)==int and w>0 for w,c in trial))
        values=[0]*(4*width)
        weight=0
        for w,c in trial:
            d=list(distances(nodes,first,width,rank,c))
            require(len(d)==len(values))
            for i,k in enumerate(d):
                values[i]+=w*k
            weight+=w
        bound=Q(max(values),UNIT*weight)+rest
        require(bound<=TARGET)
        summary.append((bound,first))
    best,start=max(summary)
    count=sum(map(len,rows))
    print('Width',width,'rank',rank,'windows',len(rows),'subspaces',count,
          'controls',count*width*4,'upper',decimal(best,True),'start',start)


def main():
    nodes,a,b=json.loads(Path(__file__).with_suffix('.json').read_text(encoding='ascii'))
    require(len(set(nodes))==len(nodes) and all(type(i)==int and 0<=i<=M for i in nodes))
    validate(nodes,a,90,6)
    validate(nodes,b,68,5)
    # After scaling by 10^6: norm <= 255*m+37; output <= 840*m+160.
    require(255**2+790**2<=840**2 and 255*37<=840*160 and 37<=160)
    print('C7(z)^2 <= ||Uz||^2 + (0.000790 * mass)^2.')
    print('If ||Uz|| <= 0.000255*mass+0.000037, C7(z) <= 0.000840*mass+0.000160.')


if __name__=='__main__':
    main()
