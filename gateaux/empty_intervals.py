"""Nine-site W-null charges by secants with empty intervals. Standard library."""
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
import json
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify_secants import (grams, W, FULL, U, G, regression, operator, rest, root, decimal, require,
                      curve, hermite, L, D, EPS, product_controls, stencil)


def interpolate(row):
    lo,hi,a,b,c,d,f,g,w,q=row
    n=hi-lo+1
    require(0<=lo<=a<=b<=c<=d<=hi<=128 and n>=100)
    require(type(q)==int and 0<q<50)
    require(f[0]==g[-1]==U and f[-1]==g[0]==0)
    values=[f,g,[U-i-j for i,j in zip(f,g)]]
    base=W
    qs=[q,q,100-2*q]
    require(all(len(v)==n and all(type(t)==int for t in v) for v in values+[w]))
    require(min(w)>0)
    table=[hermite(v) for v in values]
    require(all(abs(j)<=72*U for a in table for x in a for j in x))
    ranges=curve(table)
    ga,r=grams(FULL,base,lo,hi)
    g=[line[lo:hi+1] for line in G[lo:hi+1]]
    num,den=regression(r,w)
    operators=[operator(base,ga,r,g,num,den,v) for v in values]
    common=lcm(*qs)
    total=sum(qs)
    normscale=(L*D)**2*D
    yy=[[v*(L*D)**2 for v in line] for line in g]
    bound=Q(0)
    for k in range(n-1):
        if a<=k+lo<b or c<=k+lo<d: continue
        p,rows=stencil(k,n)
        for degree in range(7):
            score=0
            for (xx,yx,_),data,q in zip(operators,table,qs):
                x,z,t=product_controls(rows,data[k],degree)
                v=0
                for i in range(4):
                    ii=p+i
                    for j in range(4):
                        jj=p+j
                        v+=x[i]*x[j]*xx[ii,jj]-2*z[i]*x[j]*yx[ii,jj]+z[i]*z[j]*yy[ii][jj]
                score+=v*(common//q)
            bound=max(bound,Q(score*total,common*t*t*normscale))
    error=root(bound+sum(Q(total,q) for q in qs)*EPS)
    extra=rest*sum(2+hs for _,_,hs in operators)
    return error,extra,ranges



START,SHORT,GAP=100,78,20
TARGET=Q(1220,10**6)


def universe():
    return {(i,j,r,s) for i in range(128-START) for j in range(i+START,128)
            for r in (0,1) for s in (0,1)}


def cover(row,remaining):
    require(all(type(v)==int for v in row[:6]))
    lo,hi,a,b,c,d,f,g,wgt,q=row
    error,extra,ranges=interpolate(row)
    unit=36*U
    out={}
    for i,j,r,s in sorted(remaining):
        if not (lo<=i<j<hi):continue
        if a<b and not (r and i+1<=a<b<=i+GAP):continue
        if c<d and not (s and j+1-GAP<=c<d<=j):continue
        # x_2 <= left and x_8 >= right in 1/128 units.
        left=j+1-SHORT if r else i+GAP
        right=i+SHORT if s else j+1-GAP
        x=ranges[i-lo]
        y=ranges[j-lo]
        w=Q(y[0]-x[1],unit)
        if w<=0 or x[1]>=0 or y[0]<=0: continue
        gamma=Q(max(x[2],y[2]),unit)
        delta=Q(max(unit+x[1],unit-y[0]),unit)
        def point(k):
            return Q(g[k-lo]-f[k-lo],U),1-Q(f[k-lo]+g[k-lo],U)
        def secant(first,second):
            u,v=point(first)
            p,z=point(second)
            t=(z-v)/(p-u)
            return t,v-u*t
        if i+1>=left or right>=j: continue
        if point(left)[0]>=0 or point(right)[0]<=0:continue
        sl,al=secant(i+1,left)
        sr,ar=secant(right,j)
        if w*sl<=gamma or -w*sr<=gamma:continue
        left_factor=1/(w*sl-gamma)
        right_factor=1/(-w*sr-gamma)
        edge=(left_factor+right_factor)*gamma*(1+delta/w)
        middle=left_factor*max(0,1-al)+right_factor*max(0,1-ar)
        u,v=1+2*edge,1+2*middle
        cap=error*root((2*q*u*u+(100-2*q)*v*v)/100)+extra*max(u,v)
        if cap<=TARGET:out[i,j,r,s]=cap
    return out



def main():
    rows=json.loads(Path(__file__).with_suffix(".json").read_text(encoding="ascii"))
    remaining=universe()
    print("Endpoint pairs:",len(remaining)//4,"with four neighbour patterns:",len(remaining))
    require(len(remaining)==1624)
    windows=[0]*3
    branches={(r,s):[] for r in (0,1) for s in (0,1)}
    for row in rows:
        hits=cover(row,remaining)
        require(hits)
        remaining.difference_update(hits)
        windows[int(row[2]<row[3])+int(row[4]<row[5])]+=1
        for (i,j,r,s),cap in hits.items():
            branches[r,s].append((cap,i,j))
    require(not remaining)
    print("Templates by number of holes (0/1/2):",windows,"total",sum(windows))
    for case,scores in branches.items():
        bound,i,j=max(scores)
        require(len(scores)==406 and bound<=TARGET)
        print("Far neighbours",case,"cases",len(scores),"upper",decimal(bound,True),"at",(i,j))
    print("W-null nine-site long branch <= 0.001220")


if __name__=='__main__':
    main()
