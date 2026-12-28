"""Joint completion of squares, P-based nine-site certificates. Python 3.10+."""
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent))
from scalar_credit import (FULL,U,G,rest,root,decimal,require,curve,hermite,L,D,
                       product_controls,stencil,dot,products,positive_inverse,
                       adjugate_solve,cover,read,universe,HEAD,TAIL,GAP)

J=range(9)
require(FULL==(0,8,24,43,63,84,103,120,128) and D==10**38)
require((HEAD,TAIL,GAP)==(97,78,20))
X=[[g[j] for j in FULL] for g in G]
K=[X[i] for i in FULL]
invK=positive_inverse([[Q(v+258*(i==j),D) for i,v in enumerate(row)] for j,row in enumerate(K)])

def propose(x,wt,tau):
    y=[[v*w for v,w in zip(c,wt)] for c in zip(*x)]
    A=products(y,list(zip(*x)))
    A=[[v+tau*D*u for v,u in zip(a,k)] for a,k in zip(A,K)]
    den,adj=adjugate_solve(A,[[int(i==j) for i in J] for j in J])
    return products(adj,list(zip(*y))),den

def certify(row,arc):
    key,lo,hi,a,b,c,d,tau,wt,lamb,*span=row
    require(all(type(x)==int for x in row[:8]+row[9:]) and lamb>0 and tau>0)
    p0,p1=span or (lo,hi)
    require(0<=lo<=p0<=a<=b<=c<=d<=p1<=hi<=128 and [lo,hi]==arc[:2])
    n=hi-lo+1
    require(len(wt)==n and all(type(w)==int and w>=0 for w in wt))
    f,g,_,q=arc[6:]
    require(type(q)==int and 0<q<50)
    require(f[0]==g[-1]==U and f[-1]==g[0]==0)
    values=[f,g,[U-i-j for i,j in zip(f,g)]]
    require(all(len(v)==n and all(type(x)==int for x in v) for v in values))
    table=[hermite(v) for v in values]
    require(all(abs(j)<=72*U for arr in table for line in arr for j in line))
    ranges=curve(table)
    qs=(q,q,100-2*q)
    common=lcm(*qs)
    weights=[100*common//w for w in qs]
    # Lifted grid Gram. X with no shift is a *trial* rather than its cross block.
    gram=[[G[lo+i][lo+j]+258*(i==j) for i in range(n)] for j in range(n)]
    x=X[lo:hi+1]
    num,den=propose(x,wt,tau)
    M=[[0]*9 for _ in J]
    columns=[]
    for w,v in zip(weights,values):
        coef=[[s*D*L*u//(den*U) for s,u in zip(line,v)] for line in num]
        require(sum(sum(map(abs,line)) for line in coef)<=10**9*L)
        col=products(gram,coef)
        columns.append(col)
        h=products(coef,list(zip(*col)))
        M=[[mi+w*vi for mi,vi in zip(mr,hr)] for mr,hr in zip(M,h)]
    # M/(common L² D) is the mixed normal matrix on inputs in R^9.
    lam=Q(lamb,1000)
    V=positive_inverse([[lam*invK[i][j]-Q(M[i][j],common*L*L*D)
                         for j in J] for i in J])
    S=10**17
    V=[[round(v*S)+9*(i==j) for i,v in enumerate(line)] for j,line in enumerate(V)]
    xx=products(x,M)
    best=Q(0)
    LD=L*D
    for cell in range(p0,p1):
        if a<=cell<b or c<=cell<d:continue
        k=cell-lo
        p,st=stencil(k,n)
        loc=range(p,p+4)
        gg=[line[p:p+4] for line in gram[p:p+4]]
        for deg in range(7):
            qq=0
            v=[0]*9
            for w,col,tab in zip(weights,columns,table):
                u,z,t=product_controls(st,tab[k],deg)
                qq+=w*dot(z,[dot(z,g0) for g0 in gg])
                for i,zi in zip(loc,z):
                    wzi=w*zi
                    v=[vi+wzi*cj for vi,cj in zip(v,col[i])]
            bx=[dot(u,line) for line in zip(*x[p:p+4])]
            mx=[dot(u,line) for line in zip(*xx[p:p+4])]
            # qq/(common D t²), v/(common L D t), bx/(D t), mx/(common L² D² t)
            q0=qq*LD*LD+dot(bx,mx)-2*LD*dot(bx,v)
            diff=[LD*i-j for i,j in zip(v,mx)]
            top=q0*S*common*L*L*D+dot(diff,[dot(diff,v0) for v0 in V])
            best=max(best,Q(top,S*(common*LD*LD*t)**2))
    tail=rest*(root(sum(Q(400,w) for w in qs))+root(lam))+Q(10**12,D)
    return best,tail,lam,ranges

def checks():
    _,arcs=read()
    trials=json.loads(Path(__file__).with_suffix('.json').read_text('ascii'))
    require(len(trials)==50)
    for i,row in enumerate(trials):
        require(type(row[0])==int and 0<=row[0]<len(arcs))
        arc=arcs[row[0]]
        cost2,tail,lam,rg=certify(row,arc)
        weights=cover(row[:9]+row[10:],arc,(Q(1),Q(0),Q(1),Q(1),rg))
        yield i,cost2,tail,lam,{k:v[0] for k,v in weights.items()}

if __name__=='__main__':
    limits={0:774210868,10:808310872,20:918611010,21:933176039,
            22:949556781,23:972735294,24:1008793983}
    best={r:{} for r in limits}
    for i,cost2,tail,lam,weights in checks():
        for r,dct in best.items():
            rr=Q(r,10**6)
            raw=root(cost2)+tail
            val=root(cost2+lam*rr**2)+tail
            for k,amp in weights.items():
                dct[k]=min(dct.get(k,(1,)),(max(amp*raw,amp*val-rr),i))
    for r,dct in best.items():
        require(dct.keys()==universe() and len(dct)==1984)
        (v,i),k=max((v,k) for k,v in dct.items())
        require(v<=Q(limits[r],10**12))
        print('P length',r,'/10^6 bound',decimal(v,True),'case',k,'template',i)
    print('Long cases',len(universe()),'templates',50)
