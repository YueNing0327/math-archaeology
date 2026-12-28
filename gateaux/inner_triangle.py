"""A fixed triangle inside every supporting triangle: nine points with WUz=0.
Only Python 3.10+ and earlier local integer checks are needed.
"""
from fractions import Fraction as Q
from pathlib import Path
from math import isqrt
import sys,json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from verify_secants import (W, FULL, U, G, grams, regression, operator, rest,
    decimal, require, hermite, L, D, EPS, product_controls, stencil)

LIMIT=Q(1060,10**6)
PREC=10**15
require(FULL==(0,8,24,43,63,84,103,120,128) and W==[[int(j in (i,i+1)) for j in range(9)] for i in range(8)])
require(EPS==Q(1,10**12) and D==10**38 and L==10**14 and U==10**11)
require(rest==Q(540*3,2*24*128**4))

def cross(v,w):
    a,b,c=v; x,y,z=w
    return b*z-c*y,c*x-a*z,a*y-b*x

def inside(control,r,s,m,n,left,right,tilt):
    # Enforce a linear coordinate ordering the outer controls against
    # all possible interior controls. Monotonicity inside is unnecessary.
    y=[(g-f)*10**8+tilt*z for f,g,z in control]
    mid=range(3*left if r<left else 0,3*right+1 if right<s else len(control))
    for i in range(3*r+1):
        require(all(y[i]<y[j] for j in mid if i<j))
    for i in range(3*s,len(control)):
        require(all(y[i]>y[j] for j in mid if j<i))
    # A,B are controls for t_1, t_9. T runs between in parameter order.
    for i in range(3*r+1):
        A=control[i]
        for j in range(3*s,len(control)):
            B=control[j]
            u,v,w=cross(A,B)
            require(min(u,v,w)>0)
            for x,y,z in control[i+1:j]:
                require(x*u+y*v+z*w>0)
    for i in range(3*r+1):
        for j in range(i+1,3*m+1):
            require(max(cross(control[i],control[j]))<0)
    for j in range(3*s,len(control)):
        for i in range(3*n,j):
            require(max(cross(control[i],control[j]))<0)

def table_for(row,resolution=1):
    lo,hi,a,b,c,d,h,k,f,g,weights,tilt=row
    require(type(tilt)==int)
    require(all(type(x)==int for x in row[:8]))
    require(0<=lo<a<=b<=h<k<=c<=d<hi<=128*resolution)
    require(a<h and k<d and hi-lo>=97)
    require(all(len(v)==hi-lo+1 and all(type(t)==int for t in v) for v in (f,g,weights)))
    require(min(weights)>0)
    values=[f,g,[U-x-y for x,y in zip(f,g)]]
    table=[hermite(v) for v in values]
    require(all(max(map(abs,cell))<=72*U for col in table for cell in col))
    control=list(zip(*([v for cell in col for v in cell[:3]]+[col[-1][3]] for col in table)))
    require(all(sum(v)==36*U for v in control))
    return values,table,control

def cost(row,values,table,refined=None):
    lo,hi,a,b,c,d,h,k,f,g,weights,tilt=row
    if refined is None:
        ga,r=grams(FULL,W,lo,hi)
        grid,tail=G,rest
    else:
        grid,tail,ga,all_r=refined
        r=all_r[lo:hi+1]
    local=[r[lo:hi+1] for r in grid[lo:hi+1]]
    num,den=regression(r,weights)
    ops=[operator(W,ga,r,local,num,den,v) for v in values]
    scale=(L*D)**2*D
    yy=[[v*(L*D)**2 for v in line] for line in local]
    peak=count=0
    for cell in range(lo,hi):
        if a<=cell<b or c<=cell<d:continue
        p,st=stencil(cell-lo,hi-lo+1)
        loc=range(p,p+4)
        for degree in range(7):
            count+=1
            total=0
            for (xx,yx,_),col in zip(ops,table):
                x,z,t=product_controls(st,col[cell-lo],degree)
                val=0
                for i,xi,zi in zip(loc,x,z):
                    for j,xj,zj in zip(loc,x,z):
                        val+=xi*xj*xx[i,j]-2*zi*xj*yx[i,j]+zi*zj*yy[i][j]
                bas=t*t*scale
                upper=val+bas//10**12
                require(upper>=0)
                total+=isqrt(upper*PREC**2//bas)+1
            peak=max(peak,total)
    extra=tail*sum(2+hs for _,_,hs in ops)
    return Q(peak,PREC)+extra,count

def cases():
    return {(i,j,m,n) for i in range(31) for j in range(i+97,128)
            for m in range(i,j-82+1) for n in range(i+82,j+1)}

def hits(row):
    lo,hi,a,b,c,d,h,k=row[:8]
    return {(i,j,m,n) for i in range(lo,a) for j in range(max(d,i+97),hi)
            for m in range(max(i,b if a<b else lo),min(h,j-81))
            for n in range(max(k,i+82),min(j+1,c if c<d else hi))}

def main():
    rows=json.loads(Path(__file__).with_suffix('.json').read_text(encoding='ascii'))
    todo=cases()
    print('Long W-null cases',len(todo),'templates',len(rows),flush=True)
    worst=total=0
    for idx,row in enumerate(rows):
        lo,hi,a,b,c,d,h,k=row[:8]
        values,table,control=table_for(row)
        inside(control,a-lo,d-lo,h-lo,k-lo,b-lo,c-lo,row[-1])
        bound,count=cost(row,values,table)
        if bound>worst:worst,where=bound,idx
        require(bound<=LIMIT)
        total+=count
        todo.difference_update(hits(row))
    require(not todo)
    print('Controls',total,'maximum',decimal(worst,True),'template',where)
    print('Nine points, WUz=0: C7 <=',decimal(LIMIT,True),'times mass.')

if __name__=='__main__':
    main()
