"""Two- and three-anchor compression certificates. Python standard library."""
from pathlib import Path
import sys,json
from fractions import Fraction as Q
from math import isqrt,comb
from itertools import product

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from alternating import M, T, D, REST, ERR, gram, cubic_rows, dot, require

P=10**12    # multiplier and matrix
Z=10**31    # synthetic axes
C=10**20    # projected coordinates
U=10**12    # compression scalar kernel
N=18
anchors=list(range(0,129,2))
require(M==128 and D==10**38 and ERR*D<T and REST<Q(126,10**9))
G=[[gram(i,j)*D//T for j in range(129)] for i in range(129)]


def mul(A,B):
    col=list(zip(*B))
    return [[dot(a,b) for b in col] for a in A]


def coordinates(axis):
    require(len(axis)==N and all(len(row)==len(anchors) for row in axis))
    require(all(type(v)==int for row in axis for v in row))
    G0=[[G[i][j] for j in anchors] for i in anchors]
    B=[]
    inner=[]
    for row in reversed(axis):
        u=[x*Z for x in row]
        for z,gz in zip(B,inner):
            top,bot=dot(u,gz),dot(z,gz)
            u=[x-y*top//bot for x,y in zip(u,z)]
        norm=isqrt(dot(u,[dot(line,u) for line in G0])//D)
        require(norm>0)
        u=[x*Z//norm for x in u]
        require(sum(map(abs,u))<=10**6*Z)
        B.append(u)
        inner.append([dot(line,u) for line in G0])
    for i,gi in enumerate(inner):
        total=sum(abs(dot(gi,b)-int(i==j)*D*Z*Z) for j,b in enumerate(B))
        require((total+2*N*10**12*Z*Z)*10**18<=D*Z*Z)
    out=mul([[row[j] for j in anchors] for row in G],list(zip(*B[::-1])))
    return [[v*C//(D*Z) for v in row] for row in out]


def inverse(n,H):
    # H is P times the row-action matrix: A maps coordinate vector c to H^T c/P.
    require(len(H)==N and all(len(row)==N for row in H))
    require(all(type(x)==int for row in H for x in row))
    R=mul(list(zip(*H)),H)
    X=[[Q(n*n,10**6)*int(i==j)-Q(R[i][j],P*P) for j in range(N)] for i in range(N)]
    X=[row+[Q(int(i==j)) for j in range(N)] for i,row in enumerate(X)]
    negative=0
    for i in range(N):
        p=X[i][i]
        require(p!=0)
        if p<0:negative+=1
        X[i]=[e/p for e in X[i]]
        for k in range(N):
            if k!=i:
                a=X[k][i]
                X[k]=[v-a*w for v,w in zip(X[k],X[i])]
    require(negative==2)
    E=[[Q(n*n,10**6)*x-int(i==j) for j,x in enumerate(row[N:])] for i,row in enumerate(X)]
    require(max(sum(map(abs,row)) for row in E)<=180)
    return [[int(x*C) for x in row] for row in E]


def scalar_kernel(E,points):
    # W=n^2(n^2 I-AA*)^-1=I+Q E Q*. Stored W Gram error <=3/U.
    EV=mul(points,E)
    require(all(dot(row,row)<=100*C**4 for row in EV))
    W=[[G[i][j]*U//D+dot(a,b)*U//C**3 for j,b in enumerate(points)] for i,a in enumerate(EV)]
    require(all(W[i][j]==W[j][i] for i in range(129) for j in range(129)))
    return W


def coeff(i):
    lo=min(max(i-1,0),125)
    return [[(lo+j,x) for j,x in enumerate(row) if x] for row in cubic_rows(i-lo)]


def blend(values,t):
    return sum(values[i]*u for i,u in t)


def vec(values,t):
    return [sum(values[i][k]*u for i,u in t) for k in range(N)]


def quad(G,r,s):
    return sum(G[i][j]*x*y for i,x in r for j,y in s)


def control(k):
    return [(a,k-a,comb(3,a)*comb(3,k-a)) for a in range(max(0,k-3),min(k,3)+1)]


def angular(y,H,points,n):
    require(len(y)==129 and all(type(x)==int for x in y))
    require(sum(x*x for row in H for x in row)<30**2*P**2)
    mapped=mul(points,H)
    hi=0
    for i in range(128):
        v=coeff(i)
        q=[blend(y,r) for r in v]
        require(min(q)>=-18*P and max(q)<=18*P and q==sorted(q))
        for j in range(7):
            den=18**2*comb(6,j)*P
            a=[(idx,x*k*q[u]) for u,w,k in control(j) for idx,x in v[w]]
            b=[(idx,x*k*18*P) for u,w,k in control(j) for idx,x in v[w]]
            require(max(sum(abs(x) for _,x in row) for row in (a,b))<=2*den)
            W=vec(mapped,b)
            E=quad(G,a,a)*C**2*P**2//D-2*P*dot(W,vec(points,a))+dot(W,W)
            hi=max(hi,isqrt(max(0,E)*10**18//((den*P*C)**2))+1)
    eps=isqrt(hi*hi+10**6)+1+126*3
    lower={}
    for d in [124,120,112,104,100,94]:
        lower[d]=min((blend(y,t)-blend(y,r))*10**6//(36*P)
                     for i in range(128-d) for r,t in zip(coeff(i),coeff(i+d)))
    print('control norm x1e9',hi,'eps x1e9',eps,'span lower x1e6',lower,flush=True)
    return eps,lower


def secants(W):
    # R[i][j] controls the deviation from bilinear (i!=j) or linear (i==j) interpolation.
    A=[coeff(i) for i in range(128)]
    R=[[0]*128 for _ in A]
    for i,a in enumerate(A):
        err=0
        for j in range(7):
            h=sum(w*quad(W,a[k],a[l]) for k,l,w in control(j))
            v=((6-j)*W[i][i]+j*W[i+1][i+1])*54*comb(6,j)
            err=max(err,abs(h-v)//(324*comb(6,j))+1)
        R[i][i]=err+7*10**6
        for j,b in enumerate(A[:i]):
            err=0
            for k,p in enumerate(a):
                for l,q in enumerate(b):
                    v=36*((3-k)*(3-l)*W[i][j]+k*(3-l)*W[i+1][j]+
                          (3-k)*l*W[i][j+1]+k*l*W[i+1][j+1])
                    err=max(err,abs(quad(W,p,q)-v)//324+1)
            R[i][j]=R[j][i]=err+7*10**6
    return R


def pair(W,R):
    worst=0
    for a in range(0,50):
        for b in range(78,128):
            for x,y in product((a,a+1),(b,b+1)):
                xx=W[x][x]+R[a][a]+R[a][b]
                yy=W[y][y]+R[b][b]+R[a][b]
                if xx>=0 or yy>=0 or xx*yy<=W[x][y]**2:worst+=1
    print('Pair boxes 2500; failed',worst)
    require(worst==0)


def triple(W,R):
    failed=[]
    for a,b,c in product(range(35),range(42,86),range(93,128)):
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
    print('Triple boxes 53900; failed',len(failed))
    require(not failed)

LIMIT=1004
SWITCH=Q(54,100)
BINS=[(124,128,1464),(120,124,1544),(112,120,1730),
      (104,112,2082),(100,104,2731),(94,100,3167)]


def joint(n,eps,lo):
    # Inputs from spectral, spectral_faces and verify_sleeves.
    # If the single-deletion denominator is less than LIMIT,
    # b*L < LIMIT - 430*b, and 128*span > 94.
    require(1054>LIMIT and LIMIT<1464 and 2*LIMIT<2078)
    require(2*(LIMIT-430*SWITCH)<1230*(1+SWITCH**2))
    require((Q(LIMIT,605)-SWITCH)**2 < 1+SWITCH**2)
    require(eps<=50000 and 1400<=n<=1700)
    for d0,d1,R in BINS:
        b=Q(LIMIT,R)
        if n==1620:
            b=min(b,SWITCH)
        elif b<=SWITCH:
            continue
        # b*n/1000 + eps/1e9*(LIMIT-430*b)/sqrt(1+b^2) increases.
        a=Q(lo[d0],10**6)
        h=Q(n,1000)*b
        f=Q(eps,10**9)*(LIMIT-430*b)
        require(a>h and (a-h)**2*(1+b*b)>f*f)
        floor_root=isqrt((1+b*b).numerator*10**24//(1+b*b).denominator)
        cap=h+f*10**12/floor_root
        up=cap.numerator*10**9//cap.denominator+1
        require(up<lo[d0]*1000)
        print('span',d0,d1,'contrast >=',lo[d0]*1000,'vs cap <=',up,'in 1e-9')


def main():
    proposal=json.loads((HERE/'anchor_operators.json').read_text(encoding='ascii'))
    points=coordinates(proposal['axes'])
    for case,n in zip(proposal['cases'],[1407,1620],strict=True):
        require(case['n']==n)
        H=case['M']
        print('Operator bound',n,'/1000')
        E=inverse(n,H)
        W=scalar_kernel(E,points)
        R=secants(W)
        eps,lo=angular(case['y'],H,points,n)
        if n==1407: triple(W,R)
        else:pair(W,R)
        joint(n,eps,lo)
    print('Every eight-point single-deletion gap <= 1/',LIMIT)


if __name__=='__main__':
    main()
