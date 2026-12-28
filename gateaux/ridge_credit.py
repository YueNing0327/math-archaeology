"""Nine-site true gap with a small projected component; Python 3.10+, standard library.

The only variable data are the saved window labels, ridge parameters and weights.
The regression is a proposal; the proof uses its rounded coefficients directly.
"""
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
import sys,json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from verify_secants import (grams,W,FULL,U,G,rest,root,decimal,require,curve,
                          hermite,L,D,EPS,product_controls,stencil,projection,adjacent,
                          dot,products,positive_inverse)
from verify_groups import adjugate_solve


EXTRA=(81,71,34,111,14)
NODES=FULL+EXTRA
BASE=[v+[0]*len(EXTRA) for v in W]+[
    [int(i==j) for j in range(len(NODES))] for i in range(9,len(NODES))]
GA,X=grams(NODES,BASE,0,128)
RANK=len(BASE)
require(D==10**38 and L==10**14 and U==10**11 and EPS==Q(1,10**12))
require(FULL==(0,8,24,43,63,84,103,120,128) and W==adjacent(9))


def complement():
    """Trial representatives of the five auxiliary columns modulo W."""
    inv=positive_inverse([[Q(a) for a in row[:8]] for row in GA[:8]])
    sub=[[0]*len(NODES) for _ in range(8)]
    for i in range(8,RANK):
        y=[round(L*dot(t,GA[i][:8])) for t in inv]
        sub.append([L*b-dot(y,c[:8]) for b,c in zip(BASE[i],zip(*BASE))])
    require(max(sum(map(abs,a)) for a in sub)<=100*L)
    g=[[G[i][j] for j in NODES] for i in NODES]
    return [[round(Q(u,L*L)) for u in row] for row in products(sub,products(sub,g))]

GP=complement()

def propose(r,weights,tau):
    y=[[x*w for x,w in zip(c,weights)] for c in zip(*r)]
    mat=products(y,list(zip(*r)))
    mat=[[z+tau*D*a for z,a in zip(line,b)] for line,b in zip(mat,GP)]
    den,adj=adjugate_solve(mat,[[int(i==j) for j in range(RANK)] for i in range(RANK)])
    num=products(adj,list(zip(*y)))
    return num,den


def operator(r,g,num,den,y):
    coeff=[[x*D*L*v//(den*U) for x,v in zip(row,y)] for row in num]
    require(sum(sum(map(abs,a)) for a in coeff)<=10**9*L)
    col=products(g,coeff)
    full=products(coeff,list(zip(*col)))
    hs2=Q(sum(dot(row,a) for row,a in zip(full,GA)),(L*D)**2)+EPS
    hp2=Q(sum(dot(row,a) for row,a in zip(full,GP)),(L*D)**2)+EPS
    require(hs2>=0 and hp2>=0)
    b1=products(r,full)
    n=len(y)
    xx,yx={},{}
    for i in range(n):
        for j in range(max(0,i-3),min(n,i+4)):
            xx[i,j]=dot(b1[i],r[j])
            yx[i,j]=L*D*dot(col[i],r[j])
    return xx,yx,hs2,hp2


def certify(item,arc):
    _,lo,hi,a,b,c,d,tau,wt,*span=item
    require(all(type(x)==int for x in item[:8]+span))
    require(lo==arc[0] and hi==arc[1] and len(span) in (0,2))
    p0,p1=span or (lo,hi)
    require(0<=lo<=p0<=a<=b<=c<=d<=p1<=hi<=128)
    require(tau>0 and len(wt)==hi-lo+1 and all(type(x)==int and x>=0 for x in wt))
    f,g,_,q=arc[6:]
    require(type(q)==int and 0<q<50)
    require(f[0]==g[-1]==U and f[-1]==g[0]==0)
    values=[f,g,[U-i-j for i,j in zip(f,g)]]
    require(all(len(v)==hi-lo+1 and all(type(t)==int for t in v) for v in values))
    table=[hermite(v) for v in values]
    require(all(abs(j)<=72*U for arr in table for line in arr for j in line))
    ranges=curve(table)
    r=X[lo:hi+1]
    gram=[line[lo:hi+1] for line in G[lo:hi+1]]
    num,den=propose(r,wt,tau)
    ops=[operator(r,gram,num,den,v) for v in values]
    qs=[q,q,100-2*q]
    common=lcm(*qs)
    normscale=(L*D)**2*D
    yy=[[v*(L*D)**2 for v in line] for line in gram]
    bound=Q(0)
    for cell in range(p0,p1):
        if a<=cell<b or c<=cell<d:continue
        k=cell-lo
        p,rows=stencil(k,hi-lo+1)
        for degree in range(7):
            score=0
            for (xx,yx,_,_),data,weight in zip(ops,table,qs):
                x,z,t=product_controls(rows,data[k],degree)
                v=0
                for i in range(4):
                    ii=p+i
                    for j in range(4):
                        jj=p+j
                        v+=x[i]*x[j]*xx[ii,jj]-2*z[i]*x[j]*yx[ii,jj]+z[i]*z[j]*yy[ii][jj]
                score+=v*(common//weight)
            bound=max(bound,Q(score*100,common*t*t*normscale))
    cost=root(bound+sum(Q(100,w) for w in qs)*EPS)
    tail=rest*sum(2+root(o[2]) for o in ops)
    mu=root(sum(o[3]*100/w for o,w in zip(ops,qs)))
    norm=root(sum(o[2]*100/w for o,w in zip(ops,qs)))
    return cost,tail,mu,norm,ranges

HEAD,TAIL,GAP=97,72,20
PI=Q(1230,10**6)
PROJECTION_TOLERANCE=Q(8,10**7)


def universe():
    return {(i,j,r,s) for i in range(128-HEAD) for j in range(i+HEAD,128)
            for r in (0,1) for s in (0,1)}


def cover(item,arc,payload):
    _,lo,hi,a,b,c,d,_,_,*span=item
    p0,p1=span or (lo,hi)
    f,g,_,q=arc[6:]
    cost,tail,mu,norm,ranges=payload
    unit=36*U
    out={}
    def point(k):
        return Q(g[k-lo]-f[k-lo],U),1-Q(f[k-lo]+g[k-lo],U)
    def secant(first,second):
        v,h=point(first)
        p,z=point(second)
        slope=(z-h)/(p-v)
        return slope,h-v*slope
    for i,j,r,s in sorted(universe()):
        if not p0<=i<j<p1:continue
        if a<b and not (r and i+1<=a<b<=i+GAP):continue
        if c<d and not (s and j+1-GAP<=c<d<=j):continue
        left=j+1-TAIL if r else i+GAP
        right=i+TAIL if s else j+1-GAP
        x=ranges[i-lo]
        y=ranges[j-lo]
        w=Q(y[0]-x[1],unit)
        if w<=0 or x[1]>=0 or y[0]<=0:continue
        gamma=Q(max(x[2],y[2]),unit)
        delta=Q(max(unit+x[1],unit-y[0]),unit)
        if i+1>=left or right>=j:continue
        if point(left)[0]>=0 or point(right)[0]<=0:continue
        sl,al=secant(i+1,left)
        sr,ar=secant(right,j)
        if w*sl<=gamma or -w*sr<=gamma:continue
        L1=1/(w*sl-gamma)
        L2=1/(-w*sr-gamma)
        u=1+2*(L1+L2)*gamma*(1+delta/w)
        v=1+2*(L1*max(0,1-al)+L2*max(0,1-ar))
        amp=root((2*q*u*u+(100-2*q)*v*v)/100)
        rho=cost*amp+tail*max(u,v)
        gain=mu*amp
        m=norm*amp
        def true_gap(epsilon):
            x=PI+epsilon
            t=rho+m*epsilon
            return x-(x-t)/max(gain,1)
        out[i,j,r,s]=(true_gap(0),true_gap(PROJECTION_TOLERANCE))
    return out

def main():
    trials=json.loads((HERE/'ridge_proposals.json').read_text(encoding='ascii'))
    arcs=json.loads((HERE/'empty_intervals.json').read_text(encoding='ascii'))
    # The 97-cell mixture certificate covers endpoint gap <97.
    # The independent rank-five plus one bound covers a single outlier.
    pat=(0,9,27,45,63,72)
    require(HEAD==97 and TAIL==pat[-1] and GAP==20)
    val=max(projection([a+t for t in pat],adjacent(6),a,a+TAIL)
            for a in range(129-TAIL))
    print('Rank-five residual, 57 positions:',decimal(val,True))
    require(val<Q(981,10**6))
    best=[{},{}]
    for n,item in enumerate(trials):
        require(type(item[0])==int and 0<=item[0]<len(arcs))
        arc=arcs[item[0]]
        vals=cover(item,arc,certify(item,arc))
        for case,costs in vals.items():
            for d,cost in zip(best,costs):
                d[case]=min(d.get(case,(1000,)),(cost,n))
    print('Ridge operators:',len(trials))
    for b,eps in zip(best,(Q(0),PROJECTION_TOLERANCE)):
        require(len(b)==1984 and b.keys()==universe())
        worst,case=max((z,c) for c,(z,_) in b.items())
        print('Projected norm <=', decimal(eps,True), 'all',len(b),
              'cases; upper',decimal(worst,True),'at',case)
        require(worst<Q(1,1000))
        if eps==0:require(worst<Q(982,10**6))


if __name__=='__main__':
    main()
