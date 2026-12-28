"""Upper bound for a nine-site charge with WUz=0 on the long panels.
Check the integer proposals only. No numerical optimization or NumPy is needed.
"""
from fractions import Fraction as Q
from pathlib import Path
import json
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from empty_intervals import interpolate, U, require, root, decimal

START,SHORT=97,76
LIMIT=Q(1120,10**6)
BANDS=(0,13,21,30,52)


def universe():
    boxes=set()
    bands=list(zip(BANDS,BANDS[1:]))
    for i in range(128-START):
        for j in range(i+START,128):
            cap=j+1-i-SHORT
            for l,h in bands:
                for p,q in bands:
                    if l<cap and p<cap:
                        boxes.add((i,j,l,min(h,cap),p,min(q,cap)))
    return boxes


def charge(row,data,box):
    lo,hi,a,b,c,d,f,g,wgt,q=row
    error,extra,ranges=data
    unit=36*U
    i,j,l,h,p,k=box
    if not (lo<=i<j<hi):return
    if a<b and not (i+1<=a<b<=i+l):return
    if c<d and not (j+1-p<=c<d<=j):return
    left,right=i+h,j+1-k
    x=ranges[i-lo]
    y=ranges[j-lo]
    w=Q(y[0]-x[1],unit)
    if w<=0 or x[1]>=0 or y[0]<=0: return
    gamma=Q(max(x[2],y[2]),unit)
    delta=Q(max(unit+x[1],unit-y[0]),unit)
    def point(k):
        return Q(g[k-lo]-f[k-lo],U),1-Q(f[k-lo]+g[k-lo],U)
    def secant(first,second):
        u,v=point(first)
        p,z=point(second)
        t=(z-v)/(p-u)
        return t,v-u*t
    if i+1>=left or right>=j: return
    if point(left)[0]>=0 or point(right)[0]<=0:return
    sl,al=secant(i+1,left)
    sr,ar=secant(right,j)
    if w*sl<=gamma or -w*sr<=gamma:return
    left_factor=1/(w*sl-gamma)
    right_factor=1/(-w*sr-gamma)
    edge=(left_factor+right_factor)*gamma*(1+delta/w)
    middle=left_factor*max(0,1-al)+right_factor*max(0,1-ar)
    u,v=1+2*edge,1+2*middle
    cap=error*root((2*q*u*u+(100-2*q)*v*v)/100)+extra*max(u,v)
    return cap


def main():
    here=Path(__file__).resolve().parent
    old=json.loads((here/'empty_intervals.json').read_text(encoding='ascii'))
    new=json.loads((here/'four_band_arcs.json').read_text(encoding='ascii'))
    todo=universe()
    require((START,SHORT,BANDS)==(97,76,(0,13,21,30,52)))
    require(len(todo)==6235 and len({box[:2] for box in todo})==496)
    print("Endpoint pairs 496, four distance bands per side; cases",len(todo))
    total=0
    worst=Q(0)
    for key,rows in [('Earlier',old),('Additional',new)]:
        used=cases=0
        for row in rows:
            require(all(type(x)==int for x in row[:6]))
            data=interpolate(row)
            if data[0]+data[1]>LIMIT:continue
            covered={b:v for b in todo if (v:=charge(row,data,b)) is not None and v<=LIMIT}
            if covered:
                used+=1
                cases+=len(covered)
                todo.difference_update(covered)
                bound,box=max((v,b) for b,v in covered.items())
                if bound>worst:worst,at=bound,box
        total+=cases
        print(key,'templates used',used,'cases',cases,'remaining',len(todo))
    require(not todo and total==6235 and worst<=LIMIT)
    print('Largest certified upper',decimal(worst,True),'at',at)
    print('Long nine-site branch, WUz=0: C7(z) <= 0.001120 times mass.')


if __name__=='__main__':
    main()
