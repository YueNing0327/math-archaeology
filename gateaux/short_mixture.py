"""97 contiguous cells: mixed rank-six maps, arbitrary signs and masses."""
from pathlib import Path
import sys
import json
from math import isqrt
from fractions import Fraction as Q

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from verify_local_maps import (M,D,S,H,FULL,W,basis,products,projection,decimal,rest,
                       dot,require,ROUNDING,E,CUBIC)

UNIT=10**16
TARGET=Q(1,1000)


def residuals(nodes,lo,trial):
    weight,B,C=trial
    require(type(weight)==int and weight>0)
    require(len(B)==6 and all(len(r)==8 for r in B))
    require(all(type(x)==int for r in B for x in r))
    X,_,ax=basis(FULL,products(B,list(zip(*W))))
    Y,A,ay=basis(nodes,C)
    # The input factor has squared norm <=1.9; sharpen the output to <=1.1.
    for j,r in enumerate(A):
        require(10*(sum(map(abs,r))+2*ay[j]*sum(ay)) <= 11*H)
    require(Q(8*sum(ax),S*D)<=ROUNDING)
    for h,c,g in CUBIC[4*lo:4*(lo+97)]:
        x=[dot(c,r) for r in zip(*X[h:h+4])]
        y=[dot(c,r) for r in zip(*Y[h:h+4])]
        mass=H*sum(map(abs,c))+dot(list(map(abs,x)),ay)
        val=g*H**2-2*H*dot(x,y)+dot(x,[dot(x,r) for r in A])
        val+=2*mass**2
        require(val>=0)
        yield weight*(isqrt(UNIT**2*val//(D*(18*H)**2))+1)


def main():
    nodes,table=json.loads((HERE/'short_mixture.json').read_text(encoding='ascii'))
    require(len(table)==32 and len(set(nodes))==len(nodes))
    require(all(type(t)==int and 0<=t<=M for t in nodes))
    e=projection(FULL,W,0,M)
    require(e<=E and Q(19,10)*Q(11,10)<Q(3,2)**2 and E*Q(3,2)<TARGET)
    print('W residual <=',decimal(e,True),flush=True)
    worst=Q(0)
    for lo,series in enumerate(table):
        weight=sum(w for w,b,c in series)
        values=list(map(sum,zip(*(residuals(nodes,lo,row) for row in series),strict=True)))
        require(len(values)==4*97 and weight>0)
        bound=Q(max(values),weight*UNIT)+ROUNDING+3*rest
        print(lo,lo+97,len(series),decimal(bound,True),flush=True)
        require(bound<TARGET)
        worst=max(worst,bound)
    require(worst<=Q(999688330,10**12))
    print('Rank-six maps:',sum(map(len,table)),'max mixed residual:',decimal(worst,True))
    print('C7(z) - ||WU z|| < 0.001 on every listed interval (unit mass).')


if __name__=='__main__':
    main()
