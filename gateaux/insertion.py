"""Eight anchors: exact support contacts and a uniform one-point insertion barrier.
Python 3.10+; standard library and same-directory verify_correlation only.
No floating-point arithmetic is used for either proposals or checks.
"""
from functools import lru_cache
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, factorial
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify_correlation import require, positive_inverse, show, dot, matrix_times as mv

X=(1000000000000,1090999700146,1255134455346,1408468626780,
   1573820897062,1746967381239,1913422418180,2000000000000)
X=tuple(2*x for x in X)
M=2*10**12
N=len(X)
IDX=tuple(range(N))
SIG=tuple((-1)**i for i in IDX)
ACTIVE=(0,3,7)
S=10**60
CUTOFF=48
FAC=[factorial(i) for i in range(CUTOFF+2)]
ERR=CUTOFF**2+4*S*(CUTOFF+2)//((CUTOFF+1)*FAC[-1])+1
W=4*M*M

def lower(t):
    return t.numerator*S//t.denominator

class I:
    def __init__(self,lo,hi=None):
        self.lo=lo
        self.hi=lo if hi is None else hi
        require(isinstance(self.lo,int) and isinstance(self.hi,int) and self.lo<=self.hi)
    @staticmethod
    def get(t):
        return t if isinstance(t,I) else I(lower(t),-lower(-t))
    def __add__(self,t):
        t=I.get(t)
        return I(self.lo+t.lo,self.hi+t.hi)
    __radd__=__add__
    def __neg__(self):
        return I(-self.hi,-self.lo)
    def __sub__(self,t):return self+(-t)
    def __rsub__(self,t):return -self+t
    def __mul__(self,t):
        t=I.get(t)
        v=[a*b for a in (self.lo,self.hi) for b in (t.lo,t.hi)]
        return I(min(v)//S,-(-max(v)//S))
    __rmul__=__mul__
    def __truediv__(self,t):
        t=I.get(t)
        require(t.lo>0)
        return self*I(S*S//t.hi,-(-S*S//t.lo))
    def __rtruediv__(self,t):return I.get(t)/self
    def sqrt(self):
        require(self.lo>=0)
        return I(isqrt(self.lo*S),isqrt(self.hi*S)+1)
    def midpoint(self):return (self.lo+self.hi)//2
    def print(self,label,places=22):show(label,Q(self.lo,S),Q(self.hi,S),places)

@lru_cache(None)
def gram(x,y):
    return sum(W*S//((W+(i*x-j*y)**2)*FAC[i]*FAC[j])
               for i in range(1,CUTOFF+1) for j in range(1,CUTOFF+1))

G=[[SIG[i]*SIG[j]*gram(X[i],X[j]) for j in IDX] for i in IDX]
def inverse(T):
    # ||A^-1-B^-1||_inf <= sigma^2 e/(1-sigma e), e >= ||A-B||_inf.
    R=positive_inverse([[Q(x.midpoint(),S) for x in row] for row in T])
    e=Q(max(sum(x.hi-x.lo for x in row) for row in T),S)
    sigma=max(sum(map(abs,row)) for row in R)
    require(sigma*e<1)
    r=sigma*sigma*e/(1-sigma*e)
    return [[I(lower(x-r),-lower(-x-r)) for x in row] for row in R]

def system():
    T=[[I(x-ERR,x+ERR) for x in row] for row in G]
    A=inverse(T)
    d=[A[i][i].sqrt() for i in IDX]
    w=list(map(sum,A))
    C=sum(w)
    B=inverse([[A[i][j] for j in ACTIVE] for i in ACTIVE])
    def evaluate(t):
        m=[I(0) for _ in IDX]
        for i,z in zip(ACTIVE,mv(B,[d[i]+t*w[i] for i in ACTIVE])):
            m[i]=z
        lam=mv(A,[z-t for z in m])
        L=sum(lam)
        b=dot(lam,[z-t for z in m])-1
        R=(L*L-C).sqrt()
        return b,R,m,lam
    t=I(0)
    for _ in range(45):
        b,R,_,_=evaluate(t)
        t=I((b/R).midpoint())
    rad=S//10**36
    for sign in [-1,1]:
        u=I(t.lo+sign*rad)
        b,R,_,_=evaluate(u)
        require(((u*R-b)*sign).lo>0)
    t=I(t.lo-rad,t.lo+rad)
    b,R,m,lam=evaluate(t)
    require(t.lo>0 and b.lo>0 and R.lo>0)
    require(all(m[i].lo>0 if i in ACTIVE else (lam[i]-d[i]).lo>0 for i in IDX))
    zeta=1/(sum(lam)+R)
    delta=zeta/b.sqrt()
    beta=[(z-t)/b.sqrt() for z in m]
    g=[(z-zeta*y)/b.sqrt() for z,y in zip(lam,w)]
    p=[(z-zeta*y)/R for z,y in zip(lam,w)]
    require(min(v.lo for v in p)>7*S//100)
    contacts={j:[lam[i]-A[i][j]/d[j] if i!=j else I(0) for i in IDX] for j in ACTIVE}
    require(all(q[i].lo>0 for j,q in contacts.items() for i in IDX if i!=j))
    print("Anchor numerators, denominator 10^12:",tuple(x//2 for x in X))
    t.print("Root t",38)
    delta.print("Certified gap",25)
    require(delta.lo>S*79461811461233371//10**20)
    require(delta.lo>=S*7946181146284200931906//10**25)

    # Exact all-height maximum at the eight sites.
    D=sum(d)
    alpha=dot(m,d)
    gamma=dot(m,w)/C
    rem=dot(m,mv(A,m))-C*gamma*gamma
    require(rem.lo>0 and gamma.lo>0 and (alpha-gamma*sum(lam)).lo>0)
    gap=(D*D-C).sqrt()
    J=1/((delta*(D+gap))*(delta*(D+gap)))
    mu=2*(1/C+gamma*gamma/rem)-J*(4/(gap*gap)+2*D/(gap*gap*gap))
    require(mu.lo>0)
    mu.print("Envelope curvature lower certificate",16)
    # If two neighbours have equal signs, their signed inverse correlation
    # is below -0.5 as the signs currently used strictly alternate.
    for i in range(7):
        require((2*A[i][i+1]-d[i]*d[i+1]).lo>0)
    require((3*D*D*delta*delta-1).lo>0)
    print("Other signs upper < 1/(sqrt(3) sum(d_i)).")
    (2*delta/DMAX).print("Sharp slope",22)
    print("Old mass vector, lower endpoints x 10^12:",[a.lo*10**12//S for a in p])
    return beta,g,delta,p,contacts

# Six old labels + one new label. U_K z coefficients have scale A.
A=10**16
WORST=5
DMAX=Q(X[6]-X[5],M)
CAP=150
SUBS=list(combinations(IDX,6))
def proposals(beta,g,delta,p,contacts):
    # Even a poor trial vector is valid if it passes the sign and slack checks.
    betaint=[u.midpoint() for u in beta]
    tables={}
    for J in SUBS:
        R=positive_inverse([[Q(G[i][j],S) for j in J] for i in J])
        R=[[lower(v) for v in row] for row in R]
        B=[betaint[i] for i in J]
        UQ=[dot(r,B)//S for r in R]
        h=S-dot(B,UQ)//S
        require(h>0)
        tables[J]=(R,UQ,h)
    @lru_cache(None)
    def test(y,sign):
        require(M<=y<=2*M and sign in (-1,1))
        if y in X:
            a=X.index(y)
            if sign==SIG[a]:
                js={}
                for j,q in contacts.items():
                    if j==a:continue
                    J=tuple(i for i in IDX if i not in [a,j])
                    require((sum(q)/q[a]).hi<=CAP*S)
                    js[J]=0
                return js
            if a==WORST:
                require(min(abs(y-x) for x,r in zip(X,SIG) if r==sign)==DMAX*M)
                return {J:0 for J in SUBS if a in J}
        b=[sign*r*gram(y,x) for r,x in zip(SIG,X)]
        V=gram(y,y)
        k=sum(c*I(z-ERR,z+ERR) for c,z in zip(g,b))
        dist=min(abs(y-x) for x,r in zip(X,SIG) if r==sign)
        offset=(k+delta-2*delta*Q(dist,M)/DMAX).lo
        available={}
        for J in SUBS:
            if y in X:
                z=[A*int(x==y) for x in X]
                if X.index(y) not in J:continue
            else:
                R,UQ,h=tables[J]
                u=[b[i] for i in J]
                p0=[dot(row,u)//S for row in R]
                length=isqrt(max(0, (V*S-dot(u,p0))*S//h))
                z=[0]*N
                for i,w,v in zip(J,UQ,p0):
                    z[i]=max(0,(w*length-v*S)*A//(S*S))
            require(min(z)>=0)
            mass=A+sum(z)
            if mass>CAP*A:continue
            energy=V*A*A+2*A*dot(z,b)+dot(z,mv(G,z))+ERR*mass*mass
            norm=isqrt(energy*S)+1 # scale S*A
            slack=(offset*A+sum(q.lo*v for q,v in zip(beta,z))-norm)//A
            if slack>=0:
                available[J]=slack
        return available
    return test

def cover():
    beta,g,delta,p,contacts=system()
    require(N==8 and M==X[0] and X[-1]==2*M and X==tuple(sorted(set(X))))
    require(all(x%2==0 for x in X))
    test=proposals(beta,g,delta,p,contacts)
    for sign in (1,-1):
        a=[x for x,r in zip(X,SIG) if r==sign]
        # Split at all knots and at the turn of each absolute distance.
        knots=sorted(set(X+tuple((x+y)//2 for x,y in zip(a,a[1:]))))
        todo=list(zip(knots,knots[1:]))
        used=[]
        while todo:
            x,y=todo.pop()
            A1,A2=test(x,sign),test(y,sign)
            common=set(A1)&set(A2)
            slack=max([A1[j]+A2[j] for j in common] or [-1])
            if slack*M*M >= 7*S*(y-x)**2:
                used.append((x,y))
                continue
            if y-x<=1:
                print('failed',sign,x,y,len(A1),len(A2),slack)
                raise ArithmeticError
            d=(x+y)//2
            todo.extend([(x,d),(d,y)])
        require(sum(y-x for x,y in used)==M)
        print("sign",sign,"segments",len(used),"min-width numerator",min(y-x for x,y in used))
    print('All insertion tests passed.')

if __name__=='__main__':
    cover()
