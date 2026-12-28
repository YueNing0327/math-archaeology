"""Single outlier in a moving cell. Standard library; all checks rational.
See single_outlier.md. Uses the tenth-round short-support arithmetic and tables.
"""
import json
from fractions import Fraction as Q
from pathlib import Path
from math import isqrt
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from verify_local_maps import (M, D, S, H, W, G, FULL, E, CUBIC, basis, products,
                     dot, projection, decimal, root, ROUNDING, rest,
                     require, segment, certify)
from verify_correlation import positive_inverse

MICRO = 10**6
UNIT = 10**16
require(M==128 and S==10**13 and H==S*S*D and D==10**38)
require(FULL==(0,8,24,43,63,84,103,120,128) and
        W==[[int(i==j or i+1==j) for j in range(9)] for i in range(8)])
require(E==Q(617,MICRO))

# Integer Gram table for the eight adjacent sums (scale D).
gram8=products(W,products(W,[[G[i][j] for j in FULL] for i in FULL]))
inv8=positive_inverse([[Q(v) for v in r] for r in gram8])


def leakage(nodes,B,C):
    """HS bound for (I-W)L via an explicit approximation of each output."""
    _,P,ax=basis(FULL,products(B,list(zip(*W))))
    factor=max(sum(map(abs,r))+2*m*sum(ax) for m,r in zip(ax,P))
    Y,A,ay=basis(nodes,C)
    Z=products(list(zip(*(Y[i] for i in FULL))),W)
    s=0
    for k,(z,m) in enumerate(zip(Z,ay)):
        u=[round(dot(z,r)) for r in inv8]
        rr=A[k][k]-2*dot(u,z)+dot(u,[dot(u,r) for r in gram8])
        upper=rr+2*(m+2*sum(map(abs,u)))**2
        require(upper>=0)
        s+=upper
    return Q(factor*s,H*H)


def small(nodes,entry,d):
    main,far,f,B,C=entry
    require(all(type(mask)==int and 0<mask<1<<M for mask in (main,far)))
    require(len(f)==8 and all(type(x)==int for x in f))
    require(len(B)==6 and all(len(r)==8 and all(type(v)==int for v in r) for r in B))
    X,_,ax=basis(FULL,products(B,list(zip(*W))))
    Y,A,ay=basis(nodes,C)
    require(Q(8*sum(ax),S*D)<=ROUNDING)
    q=products([f],list(zip(*W)))[0]
    Af=[dot(q,[row[j] for j in FULL]) for row in G]
    mass=sum(map(abs,q))
    require(dot(q,[Af[j] for j in FULL])+2*mass**2 <= d*d*H)
    require(Q(4*mass,S*D)<=ROUNDING)
    worst=0
    for cell in range(M):
        if not (main|far)>>cell & 1:continue
        for h,c,g in CUBIC[4*cell:4*cell+4]:
            x=[dot(c,r) for r in zip(*X[h:h+4])]
            y=[dot(c,r) for r in zip(*Y[h:h+4])]
            total=H*sum(map(abs,c))+dot(list(map(abs,x)),ay)
            square=g*H**2-2*H*dot(x,y)+dot(x,[dot(x,r) for r in A])+2*total**2
            err=isqrt(UNIT**2*square//(D*(18*H)**2))+1
            discount=dot(c,Af[h:h+4])
            # On main cells both signs have to pass. On far cells one sign suffices.
            add=abs(discount) if main>>cell&1 else -discount
            worst=max(worst,err-((-UNIT*add)//(18*S*D)))
    return Q(worst,UNIT)+2*ROUNDING+4*rest


def targets(width):
    q=set()
    for i in range(128):
        for j in range(i+97,128):
            q.add((segment(i,i+width),1<<j))
            q.add((segment(j+1-width,j+1),1<<i))
    require(len(q)==992)
    return q


def verify(nodes,table,width,tiny,d,k,r):
    require(len(set(nodes))==len(nodes) and all(type(i)==int and 0<=i<=128 for i in nodes))
    remaining=targets(width)
    maxerr=maxleak=Q(0)
    for entry in table:
        primary=entry[0]
        companion=entry[1] if tiny else primary
        leak=leakage(nodes,*entry[-2:])
        maxleak=max(maxleak,leak)
        require(leak<=k*k)
        v=small(nodes,entry,d) if tiny else certify(nodes,entry)
        maxerr=max(maxerr,v)
        require(v<=r)
        done={key for key in remaining if key[0]&primary==key[0] and key[1]&companion==key[1]}
        remaining.difference_update(done)
    require(not remaining)
    print('Width',width,'small t' if tiny else 'large t','maps',len(table),
          'leakage <=',decimal(root(maxleak),True),'residual <=',decimal(maxerr,True),flush=True)


def main():
    nodes,a,b,c=json.loads((HERE/'single_outlier.json').read_text(encoding='ascii'))
    oldnodes,old=json.loads((HERE/'local_windows.json').read_text(encoding='ascii'))
    require(projection(FULL,W,0,M)<=E)
    d=Q(72,100)
    for width,cut,threshold,low,k1,high,k2,r2 in [
        (78,430,910,a,215,old,170,1230),
        (82,530,1000,b,200,c,230,1370),
    ]:
        t,T,R=Q(cut,MICRO),Q(threshold,MICRO),Q(r2,MICRO)
        k1,k2=Q(k1,1000),Q(k2,1000)
        require(2*k1*E+2*T*d+d*d*t<=2*T)
        require(T>k2*E and R*R<=T*T+2*t*(T-k2*E))
        verify(nodes,low,width,True,d,k1,T)
        verify(oldnodes if width==78 else nodes,high,width,False,Q(0),k2,R)
        print('Single outlier, core width',width,'bound <=',decimal(T,True))


if __name__=='__main__':
    main()
