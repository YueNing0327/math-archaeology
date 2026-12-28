"""Five changes, seven points, no grid assumption. Python 3.10+ and NumPy.

The eigensolver only proposes integer arrays. Acceptance uses Python integers,
Fraction, and range-bounded signed int64 operations (see five-roots.md)."""
from pathlib import Path
from itertools import combinations_with_replacement,product
from math import comb,isqrt
from fractions import Fraction as Q
import sys,json,os
from functools import lru_cache
for env in ['OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS']:os.environ[env]='1'
import numpy as np
HOME=Path(__file__).resolve().parent
sys.path.insert(0,str(HOME))
from verify_sample_count import M,T,ERR,gram
from verify_correlation import require
require(M==128)
D=10**38
K=10**12
L=10**20
U=10**15
A=U*M**5
require(ERR*D<T)
G=[[gram(i,j)*D//T for j in range(M+1)] for i in range(M+1)]
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def matrix(X,m,n):
    require(len(X)==m and all(len(row)==n and all(type(z)==int for z in row) for row in X))
def check_orthogonal(G,scale,err):
    for j,row in enumerate(G):
        require(sum(abs(v-(scale if i==j else 0)) for i,v in enumerate(row))<=err)
def poly(roots):
    a=[1]
    for r in roots:
        a=[x*(M//2-r)+y*M for x,y in zip(a+[0],[0]+a)]
    return a
def mul(a,b):
    n,m=len(a)-1,len(b)-1
    h=[0]*(n+m+1)
    for j,r in enumerate(a):
        for k,s in enumerate(b):
            h[j+k]+=comb(n,j)*comb(m,k)*r*s
    return [v/comb(n+m,k) for k,v in enumerate(h)]
def grid_init():
    data=json.loads((HOME/'five_root_basis.json').read_text(encoding='utf8'))
    p,B,R=data['P'],data['B'],data['R']
    require(len(p)==19 and all(type(i)==int and 0<=i<=M for i in p))
    matrix(B,19,19)
    matrix(R,19,6)
    B=list(zip(*B))
    require(max(sum(map(abs,row)) for row in B)<=10**8*L)
    BX=[[dot(b,[row[j] for j in p]) for row in G] for b in B]
    BH=[[dot(b,[c[j] for j in p]) for c in BX] for b in B]
    check_orthogonal(BH,D*L**2,D*L**2//(2*K))
    require(19*2*10**16*2*K<D)
    cubics=[[[18,0,0,0],[7,18,-9,2],[2,21,-6,1],[0,18,0,0]],
            [[0,18,0,0],[-2,15,6,-1],[-1,6,15,-2],[0,0,18,0]],
            [[0,0,18,0],[1,-6,21,2],[2,-9,18,7],[0,0,0,18]]]
    res=[]
    for i in range(M):
        j=max(0,min(M-3,i-1))
        for row in cubics[i-j]:
            require(sum(map(abs,row))<=36)
            t=[dot(row,g[j:j+4]) for g in BX]
            if len(res)==3*i+1 and row==cubics[i-j][0]:continue
            g=dot(row,[dot(row,G[l][j:j+4]) for l in range(j,j+4)])
            res.append((t,g))
    require(len(res)==385)
    # scalar fit on all 32 root corners, grouped into six types
    e4=Q(540*3,2*24*M**4)
    require(e4<Q(13,10**8))
    best=0
    for b in range(6):
        q=[dot(row,poly([0]*b+[M]*(5-b))) for row in R]
        require(4*dot(q,q)<=9*A**2)
        for i in range(M):
            u=[Q(i,M),Q(i+1,M)]
            z=[v-Q(1,2) for v in u]
            h=[1+4*v for v in mul(z,z)]
            h=mul(h,h)
            val=[Q(dot(t,q),18*D*L*A) for t,g in res[3*i:3*i+4]]
            a=mul(h,val)
            rhs=[Q(1)]
            for j in range(5):rhs=mul(rhs,u if j<b else [v-1 for v in u])
            rhs=mul(rhs,[Q(1)]*3)
            hv=mul(h,[Q(1)]*4)
            require(min(hv)>0)
            best=max(best,max(abs(v-w)/s for v,w,s in zip(a,rhs,hv)))
    require(best+2*e4+Q(10**11,D)<=Q(35,10**7))
    print('scalar separator absolute error <= 0.0000035',flush=True)

    C=[]
    tail=0
    for t,g0 in res:
        # |c|<=2, |c|^2−||B*c||² corrected by Gram uncertainty
        require(g0+8*18**2<4*18**2*D)
        e=Q(g0+8*18**2,18**2*D)-Q(dot(t,t),(18*D*L)**2)+Q(1,10**11)
        tail=max(tail,e)
        C.append([v*10**8//(18*D*L) for v in t])
    require(tail<=Q(2,10**10))
    print('basis tail squared <= 2e-10',flush=True)
    return R,np.asarray(C,dtype=np.int64)

# Only propose() is exploratory.  All results from it are checked as integers
# before use. Alternative seven-spaces simply lead to other box subdivisions.
def propose(lo,hi,q8,centers,relax=.25,it=12):
    f=centers[::3].astype(float)/1.e8
    x=np.arange(M+1)/M
    g=q8.astype(float)/1.e8
    d=np.prod(np.maximum(np.maximum(x[None,:,None]-hi[:,None,:]/M,lo[:,None,:]/M-x[None,:,None]),0),axis=2)
    d=d/(1+4*(x-.5)**2)**2-5.e-6
    theta=np.sqrt(1+.15**2+2000*d/np.linalg.norm(g,axis=2).max(1)[:,None])-.15
    p=1/theta**2
    v=f[:,:13]
    tail=np.sum(f[:,13:]**2,axis=1)
    for j in range(it):
        p/=p.sum(axis=1)[:,None]
        _,w=np.linalg.eigh((v.T*p[:,None,:])@v)
        Z=w[:,:,:6]
        rx=np.sqrt(np.sum((v@Z)**2,axis=2)+tail)*1000.
        p*=((rx/theta)+1.e-5)**.7
        if j in [2,6]:
            projected=g[:,:,:13]@w[:,:,6:]
            center=projected.mean(axis=1)
            lower=(np.sum(projected*center[:,None,:],axis=2)/np.linalg.norm(center,axis=1)[:,None]).min(1)
            upper=np.linalg.norm(projected,axis=2).max(1)
            err=np.max(np.linalg.norm(np.concatenate((g[:,:,:13]@Z,g[:,:,13:]),axis=2),axis=2),axis=1)*relax
            theta=np.minimum(*[np.sqrt(np.maximum(.01,1+(err[:,None]/b[:,None])**2+2000*d/b[:,None]))-err[:,None]/b[:,None] for b in [np.maximum(.001,lower),upper]])
            theta=np.maximum(.02,theta)
    # Direction used to give a common positive lower bound for ||projection||.
    w0=g[:,:,:13].mean(axis=1)
    center=w0-(w0[:,None,:]@Z@Z.transpose(0,2,1))[:,0,:]
    direction=(1.-1.e-6)*center/np.linalg.norm(center,axis=1)[:,None]
    return [np.rint(v*10**8).astype(np.int64) for v in (Z,direction)]

P=10**8
I=np.int64
CORNERS=list(product([0,1],repeat=5))

@lru_cache(maxsize=300000)
def coeff(roots):
    a=poly(roots)
    return [dot(row,a)*P//A for row in R]

def q_matrices(lo,hi):
    x=np.where(np.array(CORNERS)[None,:,:],lo[:,None,:],hi[:,None,:])
    return np.asarray([[coeff(tuple(sorted(r))) for r in row] for row in x.tolist()],dtype=I)

def maxabs(x):
    return max(abs(int(x.min())),abs(int(x.max())))

def norm2(x):
    return (x*x).sum(axis=-1,dtype=I)

MATRIX=np.eye(6,dtype=I)*(P**2)
leftx=np.arange(M,dtype=I)
rightx=leftx+1
den=M*(M*M+4*np.maximum((leftx-M//2)**2,(rightx-M//2)**2))**2
weight=(2*10**15)//den
def check(lo,hi,mode=.25,steps=12):
    # All arrays in this block use signed int64 at known bounded scales.
    require(lo.dtype==hi.dtype==I and np.all((lo>=0)&(lo<hi)&(hi<=M)))
    q=q_matrices(lo,hi)
    Z,direction=propose(lo,hi,q,C,mode,steps)
    require(Z.dtype==direction.dtype==I and Z.shape==(len(lo),13,6)
            and direction.shape==(len(lo),13))
    require(maxabs(Z)<=P+1 and maxabs(direction)<=P)
    Zt=Z.transpose(0,2,1)
    diff=np.abs(Zt@Z-MATRIX)
    require(diff.sum(axis=2).max()<=P**2//10**6)
    require(norm2(direction).max()<=P**2)
    require(maxabs(q)<2*P and norm2(q).max()<P**2*23//10)
    # Certified rank-seven space = null(Z^t) in the first 13 exact orthonormal coordinates.
    qc=(q[:,:,:13]@Z)//P
    require(maxabs(qc)<2*P)
    qp=q[:,:,:13]-(qc@Zt)//P
    require(maxabs(qp)<2*P)
    hl=(qp@direction[:,:,None]).min(axis=1)//10**11-1
    normmax=norm2(qp).max(axis=1)
    hu=np.array([isqrt(int(v))//1000+2 for v in normmax],dtype=I)[:,None]
    require(hu.max()<=160000 and hl.min()>=-160000)
    vc=(C[:,:13]@Z)//P
    require(maxabs(vc)<=3*P)
    raw=norm2(vc)+norm2(C[:,13:])
    small=(raw.max(axis=1)<=P**2//400)
    # Cap only rows rejected by small. Upper rho squared in 1e-13 units.
    raw=np.minimum(raw,P**2//400)
    rho2=(raw+(raw//5000)+10**7)//1000+2
    target=rho2-10**7
    # Uniform over all 32 corners of the root box.
    unprojected=vc@qc.transpose(0,2,1)+C[:,13:]@q[:,:,13:].transpose(0,2,1)
    err=np.abs(unprojected).max(axis=2)
    # lhs in units of 1e-18
    score=np.maximum(hu*target,hl*target)+(err+5*10**10+4)//5
    require(maxabs(score)<8*10**15)
    L=np.maximum(np.maximum(0,lo[:,None,:]-leftx[None,:,None]),leftx[None,:,None]-hi[:,None,:])
    H=np.maximum(np.maximum(0,lo[:,None,:]-rightx[None,:,None]),rightx[None,:,None]-hi[:,None,:])
    ds=[np.ones_like(L[:,:,0])]
    for k in range(5):
        ds=[a+b for a,b in zip([v*L[:,:,k] for v in ds]+[0],[0]+[v*H[:,:,k] for v in ds])]
    feasible=small & (hl[:,0]>0)
    for k in range(6):
        s=sum(score[:,j:j+3*M:3]*comb(3,j)*comb(2,k-j) for j in range(max(0,k-2),min(3,k)+1))
        feasible &= np.all(s<=ds[k]*weight,axis=1)
    return feasible

def run():
    global R,C
    R,C=grid_init()
    require(maxabs(C)<3*P and norm2(C).max()<5*P**2)
    lo=np.array(list(combinations_with_replacement(range(0,M,32),5)),dtype=I)
    hi=lo+32
    n=0
    for depth in range(26):
        require(len(lo)>0)
        ok=np.concatenate([check(lo[j:j+96],hi[j:j+96]) for j in range(0,len(lo),96)])
        n+=int(ok.sum())
        print(depth, 'boxes',len(ok),'certified',int(ok.sum()),'total',n,flush=True)
        if ok.all():
            print('Certified: at most five sign changes, seven-point loss <= 0.001')
            return
        lo=lo[~ok];hi=hi[~ok]
        width=hi-lo
        require(width.max(1).min()>=2)
        index=np.argmax(width,axis=1)
        mask=np.eye(5,dtype=I)[index]>0
        mid=(lo+hi)//2
        bottom=np.vstack([lo,np.where(mask,mid,lo)])
        top=np.vstack([np.where(mask,mid,hi),hi])
        bottom=np.maximum.accumulate(bottom,axis=1)
        top=np.minimum.accumulate(top[:,::-1],axis=1)[:,::-1]
        valid=(bottom<top).all(axis=1)
        lo,hi=bottom[valid],top[valid]
    raise ArithmeticError('depth limit')

if __name__=='__main__':run()
