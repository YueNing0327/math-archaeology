"""Four changes, seven points, no grid assumption. Python 3.10+, stdlib."""
from pathlib import Path
from itertools import combinations_with_replacement,product
from math import comb,isqrt
from fractions import Fraction as Q
import sys,json
HOME=Path(__file__).resolve().parent
sys.path.insert(0,str(HOME))
from verify_sample_count import M,T,ERR,gram
from verify_correlation import require
require(M==128)
D=10**38
K=10**12
S=10**14
L=10**20
U=10**15
A=U*M**4
H=S*A
EPS=K//200000
TARGET=9999*K//10**7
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
    data=json.loads((HOME/'four_root_basis.json').read_text(encoding='utf8'))
    p,B,R=data['P'],data['B'],data['R']
    require(len(p)==19 and all(type(i)==int and 0<=i<=M for i in p))
    matrix(B,19,19)
    matrix(R,19,5)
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
    # scalar fit on all 16 root corners, grouped into five types
    e4=Q(540*3,2*24*M**4)
    require(e4<Q(13,10**8))
    best=0
    for b in range(5):
        q=[dot(row,poly([0]*b+[M]*(4-b))) for row in R]
        require(dot(q,q)<=9*A**2)
        for i in range(M):
            u=[Q(i,M),Q(i+1,M)]
            z=[v-Q(1,2) for v in u]
            h=[1+3*v for v in mul(z,z)]
            h=mul(h,h)
            val=[Q(dot(t,q),18*D*L*A) for t,g in res[3*i:3*i+4]]
            a=mul(h,val)
            rhs=[Q(1)]
            for j in range(4):rhs=mul(rhs,u if j<b else [v-1 for v in u])
            rhs=mul(rhs,[Q(1)]*4)
            hv=mul(h,[Q(1)]*4)
            require(min(hv)>0)
            best=max(best,max(abs(v-w)/s for v,w,s in zip(a,rhs,hv)))
    require(best+4*e4+Q(10**11,D)<=Q(5,10**6))
    print('scalar separator absolute error <= 0.000005',flush=True)
    V=[]
    for t,g in res:
        v=[(x*10**18)//(18*D*L) for x in t[:13]]
        require(dot(v,v)<16*10**36)
        upper=(g*10**20)//(18**2*D)+2
        V.append((v,upper))
    return R,V
def check_box(lo,hi,W,R,grid,target):
    matrix(W,13,7)
    Z=list(zip(*W))
    check_orthogonal([[dot(a,b) for a in Z] for b in Z],S*S,S*S//K)
    cols=[]
    err=0
    for roots in product(*zip(lo,hi)):
        z=poly(roots)
        q=[dot(row,z) for row in R]
        v=[dot(row,q) for row in Z]
        cols.append(v)
        err=max(err,dot(q,q)*S*S-dot(v,v))
    center=list(map(sum,zip(*cols)))
    c2=dot(center,center)
    require(c2>0)
    # | ||P f|| - ||Z q|| | <= 10^-9, square error <= 10^-9
    low=min(dot(v,center) for v in cols)*K//((isqrt(c2)+1)*H)-1000
    high=1+isqrt(max(dot(v,v) for v in cols)*K*K)//H+1000
    require(high>=low>0)
    es=1+isqrt((err+H*H//10**9)*K*K)//H
    def upper(v,norm):
        # v scale 10^18, norm 10^20, slack 10^-14
        r=sum(dot(z,v)**2 for z in Z)
        top=(norm+10**6)*(S*10**18)**2*(K+4)-r*K*10**20
        require(top>=0)
        dd=top*K*K//(10**20*(S*10**18)**2*(K+4))
        d=isqrt(dd)+1+130000
        t=d*d-target*target
        return max(t*low,t*high)+2*target*(d*es+EPS*K)
    scores=[upper(v,norm) for v,norm in grid]
    for i in range(M):
        # degree-four Bernstein product of all distances
        coeff=[1]
        for l,h in zip(lo,hi):
            l0=max(0,l-i,i-h)
            r0=max(0,l-i-1,i+1-h)
            coeff=[a*l0+b*r0 for a,b in zip(coeff+[0],[0]+coeff)]
        denom=(M*M+3*max((i-M//2)**2,(i+1-M//2)**2))**2
        for k in range(5):
            t=k*scores[3*i+max(0,k-1)]+(4-k)*scores[3*i+min(3,k)]
            if t*denom*comb(4,k)>8*target*K*K*coeff[k]:
                raise ArithmeticError((lo,hi,i,k,t*denom*comb(4,k),8*target*K*K*coeff[k]))
def run():
    R,grid=grid_init()
    boxes=json.loads((HOME/'four_root_boxes.json').read_text(encoding='utf8'))
    found={}
    for lo,hi,W in boxes:
        require(len(lo)==len(hi)==4 and all(type(k)==int for k in lo+hi))
        found[(tuple(lo),tuple(hi))]=W
    require(len(found)==len(boxes))
    count={}
    def walk(lo,hi,depth):
        if any(max(lo[:i+1])>=hi[i] for i in range(4)):return
        key=(tuple(lo),tuple(hi))
        if key in found:
            check_box(lo,hi,found.pop(key),R,grid,TARGET)
            count[depth]=count.get(depth,0)+1
            return
        gaps=[b-a for a,b in zip(lo,hi)]
        k=gaps.index(max(gaps))
        require(gaps[k]>=2)
        mid=(lo[k]+hi[k])//2
        walk(lo,hi[:k]+[mid]+hi[k+1:],depth+1)
        walk(lo[:k]+[mid]+lo[k+1:],hi,depth+1)
    for lo in combinations_with_replacement(range(0,M,32),4):
        l=list(lo)
        walk(l,[i+32 for i in l],0)
    require(not found)
    print("depths:",sorted(count.items()))
    print("boxes:",sum(count.values()))
    print("Certified: at most four sign changes, seven-point loss <=",str(Q(TARGET,K)))
if __name__=='__main__':run()
