"""Fixed nine sites, signed P-gap maximization, exact rational/interval certificates.
Python 3.10+, same-directory proof helpers only.  All positions are in [1,2].
"""
from fractions import Fraction as R
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from null_merge import D, ETA, kernel, inverse
from orthogonal_obstruction import S, between, box, dot, mv, quad, require
from verify_correlation import positive_inverse, show

X=(1000000,1096419,1258761,1410508,1572392,1741592,1908453,2000000)
Y=1000700
I=tuple(range(8))
J=(0,3,7)
A=tuple(D+i*(D//128) for i in (0,8,24,43,63,84,103,120,128))
# Keep y as index 8, not index 1, in all internal calculations.
ALL=tuple(x*(D//10**6) for x in X+(Y,))
SIGN=tuple((-1)**i for i in I)+(-1,)
ORDER=(0,8,1,2,3,4,5,6,7)
ZERO=box(0)
ONE=box(1)
require(ALL[0]==D and ALL[7]==2*D and D%128==D%10**6==0)
require([ALL[i] for i in ORDER]==sorted(set(ALL)))


def take(x,J):
    return [x[j] for j in J]


def sub(M,J):
    return [take(M[i],J) for i in J]


def times(t,x):
    return [t*v for v in x]


def plus(x,y):
    return [u+v for u,v in zip(x,y,strict=True)]


def product(M,N):
    return [[dot(row,col) for col in zip(*N)] for row in M]


def midpoint(M):
    return [[R(v.lo+v.hi,2*S) for v in row] for row in M]


def certified_inverse(M):
    # The midpoint is SPD.  An infinity norm perturbation preserves invertibility
    # along the entire segment to the true symmetric matrix, hence also SPD.
    B=positive_inverse(midpoint(M))
    op=max(sum(map(abs,row)) for row in B)
    e=max(sum(v.hi-v.lo for v in row) for row in M)*R(1,2*S)
    require(op*e<1)
    error=op*op*e/(1-op*e)
    return [[between(v,error) for v in row] for row in B]


def solve(M,rhs):
    # The last system is not symmetric.  Use the inverse only as a preconditioner.
    W=midpoint(M)
    B=inverse(W)
    n=len(M)
    op=max(sum(map(abs,row)) for row in B)
    e=max(sum(v.hi-v.lo for v in row) for row in M)*R(1,2*S)
    require(len(rhs)==n and op*e<1)
    proxy=mv(B,[R(v.lo+v.hi,2*S) for v in rhs])
    pred=mv(M,proxy)
    defect=max(max(abs(v.lo),abs(v.hi)) for v in (u-v for u,v in zip(rhs,pred)))
    error=op*defect/(S*(1-op*e))
    return [between(x,error) for x in proxy]


def matrices():
    K=[[between(kernel(x,y),ETA) for x in A] for y in A]
    V=[[s*between(kernel(x,y),ETA) for x,s in zip(ALL,SIGN)] for y in A]
    T=product(list(zip(*V)),product(certified_inverse(K),V))
    T=[[T[min(i,j)][max(i,j)] for i in range(9)] for j in range(9)]
    H=[[s*t*between(kernel(x,y),ETA) for x,s in zip(ALL,SIGN)]
       for y,t in zip(ALL,SIGN)]
    certified_inverse(T)
    certified_inverse(H)
    return H,T


def geometry(H,T):
    # q minimizes projected norm over nonnegative probabilities.
    j=(0,8,2,3,4,5,6,7)
    q=list(map(sum,certified_inverse(sub(T,j))))
    require(min(v.lo for v in q)>0)
    u=[ZERO]*9
    for i,v in zip(j,q):
        u[i]=v
    require(dot(T[1],u).lo>S)
    sigma=(1/sum(q)).root()
    sigma.print("nine-site minimum P norm",15)
    require(sigma.lo>R(44,10**6)*S)
    distance=(H[0][0]+2*H[0][8]+H[8][8]).root()
    distance.print("opposite pair cancellation cost",16)
    require(distance.hi<R(745,10**6)*S)
    for subset in [I,(8,1,2,3,4,5,6,7)]:
        G,U=sub(H,subset),sub(T,subset)
        certified_inverse([[R(109,100)*u-v for u,v in zip(a,b)] for a,b in zip(U,G)])
        require(max((G[i][i]-U[i][i]).hi for i in I)<R(6,10**4)**2*S)
        Q=certified_inverse(G)
        d=[Q[i][i].root() for i in I]
        require(sum(d).lo>960*S)
        if subset==I:
            require(sum(map(sum,Q)).hi<660000*S)
        else:
            require((2*Q[0][1]+d[0]*d[1]).hi<0)
    require(R(1045,1000)**2>R(109,100))
    require(R(6,10**4)**2*R(45,2045)<R(9,10**5)**2)
    require(3*960**2*R(61,10**5)**2>1)


def eight(H,T):
    H,T=sub(H,I),sub(T,I)
    Q,Z=certified_inverse(H),certified_inverse(T)
    L=product(H,Z)
    d=[Q[i][i].root() for i in I]
    def equations(alpha):
        M=[[alpha*int(i==j)-L[i][j] for j in I]+
           [-int(i==j)/d[i] for j in J]+[sum(L[i])] for i in I]
        for j in J:
            M.append(times(1/d[j],Q[j])+[ZERO]*4)
        M.append([ZERO]*8+[ONE]*3+[ZERO])
        y=solve(M,[ZERO]*8+[ONE]*3+[alpha])
        b,mu,eta=y[:8],y[8:11],y[11]
        v=quad(Q,b)-1
        c=[x-eta for x in b]
        return quad(Z,c)-v,b,mu,eta,v

    t=R(15648676687858573684338533350245990,10**34)
    rad=R(1,10**28)
    for k in (-1,1):
        check=equations(box(t+k*rad))[0]*k
        show('oriented root test x 1e31, endpoint '+str(k),R(check.lo*10**31,S),R(check.hi*10**31,S),1)
        require(check.lo>0)
    alpha=between(t,rad)
    alpha.print("contact parameter alpha",20)
    _,b,mu,eta,v=equations(alpha)
    require(min(z.lo for z in mu)>0)
    height=1/v.root()
    beta=times(height,b)
    delta=height*eta
    eta0=mv(Q,b)
    require(min((eta0[i]-d[i]).lo for i in I if i not in J)>0)
    for j in J:
        require(min((eta0[i]-Q[i][j]/d[j]).lo for i in I if i!=j)>0)
    proj=mv(Z,[u-delta for u in beta])
    B=1/sum(proj)
    p=times(B,proj)
    require(min(t.lo for t in p)>S*6//100)
    for i,t0 in enumerate(p):
        t0.print("maximizing mass "+str(i+1),12)
    B.print("maximizing P norm",14)
    delta.print("maximum P gap",15)
    (delta+B-quad(H,p).root()).print("true gap at P maximum",15)
    require(delta.lo>R(824,10**6)*S)

    # a is the weighted sum of normalized duals.  g has coordinates proj.
    a=[ZERO]*8
    for j,m in zip(J,mu):
        a[j]=m/d[j]
    c=dot(a,proj)/quad(H,proj)
    perp=(quad(Q,a)-c*dot(a,proj)).root()
    require(R(156,100)*S<alpha.lo<=alpha.hi<R(157,100)*S)
    require(R(120,100)*S<height.lo<=height.hi<R(121,100)*S)
    require(0<c.lo<=c.hi<R(112,100)*S and perp.hi<R(44,100)*S)
    height.print("height",13)
    c.print("parallel coefficient",13)
    perp.print("orthogonal remainder",13)
    for j,val in zip(J,mu):
        val.print('contact multiplier, missing '+str(j+1),12)
    return delta,beta,p,B


def exclusion():
    require(510**2<960**2-660000)
    require(R(734,10**6)*(960+510)>R(107,100))
    require(R(660000,960**2-660000)<R(159,100)**2)
    require(R(157,100)/R(47,100)<R(183,100)**2)
    require(R(157,240)<R(66,100))
    k=R(183,100)
    require(R(44,100)*k+R(112,100)*R(785,1000)*R(39,100)<R(156,100))
    require(R(44,100)*k+(R(112,100)*R(545,1000)*k*k+R(66,100))*R(14,100)<R(156,100))


def full(H,T,delta,beta,p,B):
    # Add the ninth price, using the cheapest six-old-site extension.
    extensions=[]
    for mask in combinations(I,6):
        R0=certified_inverse(sub(H,mask))
        c=take(H[8],mask)
        b=take(beta,mask)
        d=(H[8][8]-quad(R0,c)).root()
        h=(1-quad(R0,b)).root()
        require(h.lo>0 and d.lo>0)
        price=dot(c,mv(R0,b))+h*d
        z=mv(R0,[v*d/h-u for u,v in zip(c,b)])
        extensions.append((price,mask,z))
    extensions.sort(key=lambda t:t[0].lo)
    y,J,z=extensions[0]
    require(y.hi<extensions[1][0].lo and J==(0,2,4,5,6,7) and min(t.lo for t in z)>0)
    extra=[ZERO]*8+[ONE]
    for i,t in zip(J,z):
        extra[i]=t
    prices=beta+[y]
    u=p+[ZERO]
    slope=y-delta-dot(T[8],u)/B
    slope.print("right derivative with prescribed ninth mass",13)
    require(slope.hi<-R(16,10**4)*S)
    w=times(1/sum(extra),extra)
    y.print('price on added site',15)
    require((2*(delta-R(745,10**6))).lo>R(158,10**6)*S)
    for tau in [R(1,40),R(1,10**5)]:
        q=plus(times(1-tau,u),times(tau,w))
        z=quad(T,q).root()
        C=dot(q,prices)
        print("contact-line fraction",tau)
        z.print("P norm",13)
        (C-z).print("P gap",14)
        (C-quad(H,q).root()).print("true gap",14)
        if tau==R(1,40):
            require(min(v.lo for v in q)>S//100)
            require((C-z).lo>R(800,10**6)*S)
            for j,i in enumerate(ORDER):
                q[i].print("full mass "+str(j+1),12)
        else:
            require((C-z).lo>R(82438,10**8)*S)


if __name__=="__main__":
    H,T=matrices()
    geometry(H,T)
    delta,beta,p,B=eight(H,T)
    exclusion()
    full(H,T,delta,beta,p,B)
