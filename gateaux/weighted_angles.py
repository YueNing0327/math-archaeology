"""Eight-site angular certificates. Python stdlib only."""
from pathlib import Path
from fractions import Fraction as Q
import sys,json
from itertools import product
from math import isqrt
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from projected_bound import (G,D,C,P,N,mul,coordinates,require,scalar_kernel,secants,angular,blend,coeff,invert,transpose)
from spectral import check as spectrum
from short_span import window


def read(name):
    return json.loads((HERE/(name+'.json')).read_text(encoding='utf8'))


def compression(H,points,weight,n):
    nodes=(0,8,24,43,63,84,103,120,128)
    neighbors=list(zip(nodes,nodes[1:]))
    K=[[Q(sum(G[i][j] for i in a for j in b),D) for b in neighbors]
       for a in neighbors]
    Z=[[Q(u+v,C) for u,v in zip(points[i],points[j])] for i,j in neighbors]
    Y=[[Q(int(P*x),P) for x in row] for row in mul(invert(K,0),Z)]
    require(sum(x*x for row in Y for x in row)<=10**12)
    B=mul(transpose(Z),Y)
    J=mul(transpose(Y),mul(K,Y))
    scale=1-Q(weight,1000)**2
    T=[[int(i==j)-scale*(B[i][j]+B[j][i]-J[i][j]-Q(i==j,10**9))
        for j in range(N)] for i in range(N)]
    M=[[Q(x,P) for x in row] for row in H]
    R=mul(transpose(M),mul(T,M))
    n2=Q(n,1000)**2
    D0=[[n2*int(i==j)-R[i][j] for j in range(N)] for i in range(N)]
    V=invert(D0,2)
    E=[[n2*x-int(i==j) for j,x in enumerate(row)] for i,row in enumerate(V)]
    require(max(sum(map(abs,row)) for row in E)<=180)
    return [[int(x*C) for x in row] for row in E]


def pair(W,R):
    worst=0
    for a in range(0,52):
        for b in range(76,128):
            for x,y in product((a,a+1),(b,b+1)):
                xx=W[x][x]+R[a][a]+R[a][b]
                yy=W[y][y]+R[b][b]+R[a][b]
                if xx>=0 or yy>=0 or xx*yy<=W[x][y]**2:worst+=1
    print('Pair boxes 2704; failed',worst)
    require(worst==0)


def triple(W,R,lo,mid):
    failed=[]
    for a,b,c in product(range(lo),range(mid,128-mid),range(128-lo,128)):
        X=R[a][a]+R[a][b]+R[a][c]
        Y=R[b][b]+R[b][a]+R[b][c]
        Z1=R[c][c]+R[c][a]+R[c][b]
        tests=[]
        for i,j,k in product((a,a+1),(b,b+1),(c,c+1)):
            y=-W[j][j]-Y
            require(y>0)
            tests.append(((W[i][i]+X)*y+W[i][j]**2,
                          W[i][k]*y+W[i][j]*W[j][k],
                          (W[k][k]+Z1)*y+W[k][j]**2))
        if all(x<0 for x,_,_ in tests) or all(z<0 for _,_,z in tests):continue
        h,u,v=map(sum,zip(*tests))
        if all(x*v*v-2*t*u*v+z*u*u<0 for x,t,z in tests):continue
        if all(z*h*h-2*t*u*h+x*u*u<0 for x,t,z in tests):continue
        failed.append((a,b,c))
    print('Triple boxes',lo**2*(128-2*mid),'failed',len(failed))
    require(not failed)


def trace():
    windows=read("angle_windows")
    score={(x['count'],*x['interval']):spectrum(x) for x in windows}
    for rank,width,goal in [(8,126,1503),(8,117,1837),(8,109,2297),(7,100,851)]:
        for k in range(128):
            require(any(n==rank and l<=k and r>=min(k+1+width,128) and bound>=goal
                        for (n,l,r),bound in score.items()))
    require(min(score[7,0,91],score[7,37,128])>=1389)
    for k in range(0,25,3):window(k)
    old=read("spectral")
    for start in (0,30):
        require(any(x['count']==7 and x['interval']==[start,start+98] and spectrum(x)>=1054 for x in old))
    print("F8(109,117,126) >= (2297,1837,1503); F7(100)>=851; faces(91)>=1389.")

SPANS=[(96,2731,431),(101,2731,431),(104,2297,431),(109,2082,431),
       (112,1837,431),(117,1730,431),(120,1544,431),(124,1503,431),(126,1464,431)]
S=10**8
E=617*S//1000


def lower(y,d):
    return min((blend(y,t)-blend(y,r))*S//(36*P)
               for i in range(128-d) for r,t in zip(coeff(i),coeff(i+d)))


def scalar(maps,tau):
    # All lengths in 1e-3 units. T,r,w,b,K,g,c,F7,F8 are stored times S.
    T=tau*S//1000
    require(T*S+2*S*S-isqrt(4*S*S+E*E)*S-S>1000*S*S//1004)
    for d,F8,F7 in SPANS:
        ops=[(w,n,ep,lower(y,d),gap,face) for w,n,ep,y,gap,face in maps]
        todo=[(0,2*S,0,S,0)]
        depth=total=0
        while todo:
            l,r,x,y,h=todo.pop()
            total+=1;depth=max(depth,h)
            # K < 1/(T+l-sqrt(l^2+E^2))
            K=S*S//(T+l-isqrt(l*l+E*E)-1)+1
            if K*1000<1004*S:continue
            b=0
            for _ in range(9):
                # b*L/1000 <= K - F7*b/1000; hence a cap on bL/(1000 sqrt(1+b^2))
                root=isqrt(S*S+b*b)
                f=1000*K-F7*b
                if f<=0:break
                z=0
                for w,n,ep,c,gap,face in ops:
                    if gap and ((b+root)*gap<1000*K or
                                2*f*S>face*(S*S+b*b)):continue
                    # c <= b*n/1000 * sqrt(1+(1000^2/w^2-1)*y^2) + ep/1e6 * cap
                    cap=ep*f*S//(10**9*root)+1
                    high=isqrt((w*S)**2+(1000000-w*w)*y*y)+1
                    z=max(z,(c-cap)*S*1000*w//(n*high))
                z=min(z,S)
                if z<=b:break
                b=z

            if b*F8>=1000*K:continue
            # w = ||We|| is in [x,y]. If d=96 use the local lift.
            g=min(E,310*S//1000+2*r) if d==96 else E
            q=isqrt(S*S-x*x)+1
            # convex dependence on norm r for a fixed angular box
            if b>0 and all((S*S+b*b)*(u*y+g*q)**2<=b*b*(u+T)**2*S*S for u in (l,r)):continue
            if h>=26:
                print('FAIL',d,l/S,r/S,x/S,y/S,b/S,K/S,flush=True)
                raise ArithmeticError
            if h%2==0:
                a=(l+r)//2
                todo.extend(((l,a,x,y,h+1),(a,r,x,y,h+1)))
            else:
                a=(x+y)//2
                todo.extend(((l,r,x,a,h+1),(l,r,a,y,h+1)))
        print('Span >',d,'boxes',total,'max depth',depth,flush=True)
    print('Long eight-point W inequality <=',tau,'x 1e-6')

def angles(base):
    # weight, nu, residual (1e-9), two-sleeve F7 and edge face threshold, anchor boxes
    cases=[
      (550,980,114305,0,0,0,0),
      (650,1090,87691,0,0,0,0),
      (750,1220,63872,0,0,0,0),
      (920,1475,20040,0,0,0,0),
      (1000,1455,28594,694,1389,37,39),
      (1000,1364,44592,605,1054,30,42)]
    maps=[]
    points=coordinates(base['axes'])
    for (w,n,ep,gap,face,a,h),(y,H) in zip(cases,read('angle_operators'),strict=True):
        print('checking',w,n,flush=True)
        require(0<w<=1000 and n<=2*w)
        require(angular(y,H,points,n)[0]<=ep)
        E=compression(H,points,w,n)
        Z=scalar_kernel(E,points)
        rs=secants(Z)
        if a:triple(Z,rs,a,h)
        else:pair(Z,rs)
        maps.append((w,n,ep,y,gap,face))
    A=base['cases'][0]
    maps.append((1000,1407,36802,A["y"],605,1230))
    return maps


if __name__=='__main__':
    trace()
    scalar(angles(read('anchor_operators')),1120)
