"""Nine ordered anchor choices with a freely moving ninth site. Integer enclosures."""
from fractions import Fraction as Q
from math import isqrt, comb
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from insertion import I, S as BIG, M, inverse, gram, ERR, mv, require
from functools import lru_cache

S=10**18
X=(0,8,24,43,63,84,103,120,128)
ID=tuple(range(9))
TARGET=993*10**12
RMAX=591114*10**9
EMAX=252418*10**9
require(BIG%S==0 and M%128==0)
def ker(x,y):
    z=gram((x+128)*(M//128),(y+128)*(M//128))
    return I(z-ERR,z+ERR)

K=[[ker(x,y) for y in X] for x in X]
A=inverse(K)

def down(x):return x.lo//(BIG//S)
def up(x):return -((-x.hi)//(BIG//S))
def interval(x):return down(x),up(x)
def square(low,high):return low*low//S, (high*high+S-1)//S
def absbounds(x):
    a,b=x
    return max(0,-b,a),max(b,-a)
def prod(x,y):
    a,b=x;c,d=y
    u=a*c,a*d,b*c,b*d
    return min(u)//S, -(-max(u)//S)
def posprod(x,y):
    a,b=x;c,d=y
    return (a if c>=0 else b)*c//S,-(-(b if d>=0 else a)*d//S)
def sqrtbounds(x):
    a,b=x
    return isqrt(a*S),isqrt(b*S)+1

@lru_cache(None)
def basis(pts):
    T=A if len(pts)==9 else inverse([[K[i][j] for j in pts]for i in pts])
    B={i:{j:T[l][k] for k,j in enumerate(pts)}for l,i in enumerate(pts)}
    H={i:interval(B[i][i].sqrt())for i in pts}
    P={i:{j:interval(B[i][j])for j in pts}for i in pts}
    E={i:{j:interval(B[j][i]/B[i][i])for j in pts if j!=i}for i in pts}
    return (P,H,E)

def remove(pts,i):
    return tuple(j for j in pts if j!=i)

def erase(pts,c,square_gap,i):
    # Drop one column. c = coefficients of the projection onto the old span.
    _,h,E=basis(pts)
    a,b=absbounds(c[i])
    t,u=square(a*S//h[i][1],-(-b*S//h[i][0]))
    W={}
    for j,e in E[i].items():
        l,r=prod(c[i],e)
        W[j]=(c[j][0]-r,c[j][1]-l)
    return W,(t+square_gap[0],u+square_gap[1])

def rate(pts,c,square_gap):
    # Scaled inverse Gram: d^2 Q_new, d^2 = square_gap.
    P,H,_=basis(pts)
    g=sqrtbounds(square_gap)[1]
    R=S
    T=0
    v={}
    best=10**100
    cor={}
    for i in pts:
        a,b=absbounds(c[i])
        x,y=posprod(square_gap,P[i][i])
        t,u=square(a,b)
        l,h=v[i]=sqrtbounds((x+t,y+u))
        R+=l
        T+=max(0,l-b)
        best=min(best,-(-(h+b)*S//H[i][0]))
        if h:
            cor[i,9]=(1 if c[i][1]<0 else -1,a*S//h)
    m=S
    for i in pts:
        for j in pts:
            if j>=i:break
            l,h=posprod(square_gap,P[i][j])
            a,b=prod(c[i],c[j])
            x,y=absbounds((l+a,h+b))
            w=v[i][0]*v[j][0]
            T+=max(0,w//S-y)
            if w:m=min(m,-(-y*S*S//w))
            w=v[i][1]*v[j][1]
            if w:cor[j,i]=(1 if l+a>0 else -1,x*S*S//w)
    if m<S:best=min(best,-(-g*(isqrt((S+m)*S*S//(S-m))+1)//S))
    denom=R+isqrt(2*T*S)
    return -(-best*S//denom),g,denom,cor

def fixed(pts):
    P,H,_=basis(pts)
    R=sum(a for a,b in H.values())
    T=0
    m=S
    for i in pts:
        for j in pts:
            if j>=i:break
            x,y=absbounds(P[i][j])
            w=H[i][0]*H[j][0]
            T+=max(0,w//S-y)
            m=min(m,-(-y*S*S//w))
    require(m<S)
    denom=R+isqrt(2*T*S)
    return -(-(isqrt((S+m)*S*S//(S-m))+1)*S//denom)

def negative(u,m):
    b,g,p,_=u
    return min(b,-(-g*(isqrt((S-m)*S*S//(S+m))+1)//p))

def paired(u,v):
    b=u[0]+v[0]
    for key,(s,r) in v[3].items():
        t,a=u[3].get(key,(s,0))
        if s!=t and a>0 and r>0:
            b=min(b,max(negative(u,a)+v[0],u[0]+negative(v,r)))
    return b

def feasible(j,c,anchor):
    pts=remove(ID,j)
    c1,d1=erase(ID,c,(0,0),j)
    u=rate(pts,c1,d1)
    h=u[0]+anchor
    if h>TARGET:return False
    for i in pts:
        c2,d2=erase(pts,c1,d1,i)
        v=rate(remove(pts,i),c2,d2)
        d=isqrt(d2[0]*S)
        gamma=EMAX if not d else min(EMAX,-(-RMAX*RMAX//(2*d)))
        h=max(h,paired(u,v)+gamma)
        if h>TARGET:return False
    return h

def conversion():
    # Integer nodes -5,...,6. Convert interpolating polynomial to Bernstein.
    a=[]
    for k in range(-5,7):
        p=[Q(1)]
        for t in range(-5,7):
            if t!=k:
                p=[(x-t*y)/(k-t) for x,y in zip([Q(0)]+p,p+[Q(0)])]
        a.append([sum(p[i]*comb(l,i)/comb(11,i) for i in range(l+1))
                  for l in range(12)])
    return list(zip(*a))
W=conversion()
bell=[1]
for k in range(12):
    bell.append(sum(comb(k,j)*v for j,v in enumerate(bell)))
ERR12=Q(272,100)*bell[-1]*720**2/128**12

@lru_cache(None)
def coeff(t):
    return mv(A,[ker(t,x)for x in X])

@lru_cache(None)
def controls(t):
    values=[coeff(i) for i in range(t-5,t+7)]
    rows=[]
    for j in ID:
        r=[]
        eps=up(A[j][j].sqrt()*ERR12)
        for w in W:
            z=sum(x[j]*v for x,v in zip(values,w))
            r.append((down(z)-eps,up(z)+eps))
        rows.append(r)
    return rows

def split(rows):
    left=[];right=[]
    for row in rows:
        a=[row[0]];b=[row[-1]]
        while len(row)>1:
            row=[((l+x)//2,(r+y+1)//2)for (l,r),(x,y) in zip(row,row[1:])]
            a.append(row[0]);b.append(row[-1])
        left.append(a);right.append(b[::-1])
    return left,right

def check(j):
    anchor=fixed(remove(ID,j))
    total=depth=worst=0
    for t in range(128):
        todo=[(0,0,controls(t))]
        while todo:
            k,l,row=todo.pop()
            c=[(min(x[0] for x in r),max(x[1] for x in r))for r in row]
            z=feasible(j,c,anchor)
            if z is False:
                if k>=25:raise ArithmeticError((j,t,k,l))
                a,b=split(row)
                todo.extend(((k+1,l*2,a),(k+1,l*2+1,b)))
            else:
                total+=1;worst=max(worst,z);depth=max(depth,k)
    print('Replace t =',X[j],':',total,'intervals, depth',depth,
          'upper x 1e12 =',-(-worst//10**6),flush=True)
    return total

if __name__=='__main__':
    print('Total certified intervals =',sum(map(check,ID)))
