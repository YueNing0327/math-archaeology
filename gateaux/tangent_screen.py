"""Refine the scalar threshold in eight_sites_rank_nine. Prior spectral certificates are inputs."""
from pathlib import Path
from fractions import Fraction as Q
from math import isqrt, comb
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from eight_sites_rank_nine import SPANS, S, lower, gmax, require, proposals

T=99968833
require(S==10**8)
require(1004*(T+50*S-isqrt((50*S)**2+(591114*S//10**6)**2)-1)>1000*S)

def compatible(d,gap,face,F,b,K):
    if gap==0:return True
    if gap>0 and (b+isqrt(S*S+b*b))*gap<1000*K:return False
    if gap<0 and -gap*b<1000*K:return False
    if face:return 2*F*S<=face*(S*S+b*b)
    return d>=126

def skip(ops,d,F8,F7,l,r,x,y):
    g=gmax(r)
    K=S*S//(T+l-isqrt(l*l+g*g)-1)+1
    if K*1000<1004*S:return True
    b=0
    for _ in range(9):
        F=1000*K-F7*b
        if F<=0:return True
        z=b
        for w,n,ep,c,gap,face in ops:
            if not compatible(d,gap,face,F,b,K):continue
            residual=ep*F*S//(10**9*isqrt(S*S+b*b))+1
            norm=isqrt((w*S)**2+(1000000-w*w)*y*y)+1
            z=max(z,(c-residual)*S*1000*w//(n*norm))
        if z<=b:break
        b=min(z,S)
    if b*F8>=1000*K:return True
    sq=isqrt(S*S-x*x)+1
    return b>0 and all((S*S+b*b)*(u*y+g*sq)**2<=b*b*(u+T)**2*S*S for u in (l,r))

def run():
    rows=proposals()
    for d,F8,F7 in SPANS:
        ops=[(w,n,ep,lower(y,d),gap,face) for w,n,ep,y,gap,face in rows]
        todo=[(0,50*S,0,S,0)]
        depth=total=0
        while todo:
            l,r,x,y,h=todo.pop()
            total+=1;depth=max(depth,h)
            if skip(ops,d,F8,F7,l,r,x,y):continue
            require(h<37)
            if h%2==0:
                a=(l+r)//2
                todo.extend(((l,a,x,y,h+1),(a,r,x,y,h+1)))
            else:
                a=(x+y)//2
                todo.extend(((l,r,x,a,h+1),(l,r,a,y,h+1)))
        print('Span >',d,'boxes',total,'max depth',depth,flush=True)
    print('Long eight-point P inequality <=',T,'x 1e-11')

def tangents():
    e8=Q('0.001')-Q(T,1000*S)
    e7=Q('0.001')-Q('0.000252418')
    z=Q('0.000023')
    w1,w2=2*z*e8,2*z*e7/4
    require(w1>Q('0.000003786')**2 and w2>Q('0.00009272')**2)
    A=Q('1.031');L=Q('1.067');M=Q('1.398')
    # gmax functions apply at r <= 3.163; the coarser 0.617 suffices.
    require(Q('0.003163')**2+Q('0.000617')**2<Q('0.00323')**2)
    h=Q('0.00001394')
    require(4*w1*(1+A)**2 > (L*h*(A+(Q('0.00323')+L*h)/M))**2)
    require(2*z>L*Q('0.00004311'))
    print('Same-sign separation >',h,'; opposite > 0.00004311')
    bell=[1]
    for r,tu,tv in [(1,0,0),(2,56,279),(3,322,935),(4,883,1965),
                     (5,1568,2973),(6,2250,3835),(7,2868,0)]:
        bell.append(sum(comb(r-1,j)*x for j,x in enumerate(bell)))
        deriv=Q('2.72')**2*bell[-1]**2*Q(comb(2*r,r),4**r)
        if r==2:deriv=(Q('3.12')/2)**2
        if tu:require(4*deriv*Q(tu,4*12800)**(2*r)<w1)
        if tv:require(4*deriv*Q(tv,4*12800)**(2*r)<w2)
        if tu:print('Degree',r-1,'exclusions (span x 12800):',tu,tv)
if __name__=='__main__':
    tangents()
    run()
