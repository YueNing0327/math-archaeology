"""96-cell windows, uniform projected charge. Python standard library only."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import islice
import json
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from short_mixture import (M, E, FULL, W, UNIT, ROUNDING, projection, require,
                      residuals, rest, decimal)

WIDTH=96
BOUND=Q(98,10**5)


def row_bound(nodes,i,rows,width,mask=None):
    total=sum(q for q,b,c in rows)
    require(total>0)
    terms=[islice(residuals(nodes,i,r),4*width) for r in rows]
    v=list(map(sum,zip(*terms,strict=True)))
    require(len(v)==4*width)
    if mask is not None:
        v=[u for j,u in enumerate(v) if mask>>(j//4) & 1]
        require(len(v)==4*79)
    return Q(max(v),total*UNIT)+ROUNDING+3*rest


def main():
    require(M==128 and FULL==(0,8,24,43,63,84,103,120,128))
    require(W==[[int(i==j or i+1==j) for j in range(9)] for i in range(8)])
    nodes,table,extra,parts=json.loads(Path(__file__).with_suffix('.json').read_text('ascii'))
    require(len(set(nodes))==len(nodes) and all(type(t)==int and 0<=t<=M for t in nodes))
    e=projection(FULL,W,0,M)
    require(e<=E and Q(19,10)*Q(11,10)<Q(3,2)**2 and E*Q(3,2)<Q(926,10**6))
    print('W residual <=',decimal(e,True))
    for width,t,rows,first in [(96,980,table,0),(97,986,list(reversed(extra)),12)]:
        require(len(rows)==129-width-first)
        bounds=[(row_bound(nodes,i,r,width),i) for i,r in enumerate(rows,first)]
        maxbound,start=max(bounds)
        require(maxbound<=Q(t,10**6))
        count=sum(map(len,rows))
        print('Width',width,'starts',first,'through',128-width,'maps',count,'controls',count*4*width)
        print('Mixed residual <=',decimal(maxbound,True),'at window',start,start+width)
    require(len(parts)==64)
    worst=Q(0)
    for i in range(32):
        for j,(core,far) in enumerate(((0,96),(19,0))):
            raw,b,c=parts[2*i+j]
            mask=(((1<<78)-1)<<core)|(1<<far)
            require(mask<<i==raw)
            worst=max(worst,row_bound(nodes,i,[[1,b,c]],97,mask))
    require(worst<=Q(926,10**6))
    print('Difference 96, 78 cells + isolated endpoint: 64 maps, residual <=',decimal(worst,True))
    print('Projected charge bounds (96 / extra 97 / isolated): 0.000980, 0.000986, 0.000926.')


if __name__=='__main__':
    main()
