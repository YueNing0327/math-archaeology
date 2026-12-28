"""Nine-site orthogonal compression: exact two-group contacts and extremal projections.
Standard Python 3.10+. All numerical enclosures use integers or rational numbers.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
from math import isqrt
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify_correlation import require, show, dot
from verify_deletion import gram_bounds
from verify_groups import integer_gram, restrict, inverse, Bounds, COST_SCALE, SCALE, deletion_chain
from hidden_cost import CASES

EXTRA=[1000000,1069755,1197488,1341082,1492561,1649389,1802727,1934410,2000000]
NODES=tuple(range(9))
SEVEN=tuple(combinations(NODES,7))
SHARED=tuple(range(2,7))
S=10**62
E=Q(617,10**6)


class Box:
    __slots__=('lo','hi')
    def __init__(self,lo,hi):
        require(lo<=hi)
        self.lo,self.hi=lo,hi

    @staticmethod
    def exact(v):
        return Box(v*S//1,-((-v*S)//1))

    def __neg__(self):
        return Box(-self.hi,-self.lo)

    def __add__(self,a):
        a=box(a)
        return Box(self.lo+a.lo,self.hi+a.hi)

    __radd__=__add__

    def __sub__(self,a):
        return self+(-a)

    def __rsub__(self,a):
        return a+(-self)

    def __mul__(self,a):
        a=box(a)
        c=(self.lo*a.lo,self.lo*a.hi,self.hi*a.lo,self.hi*a.hi)
        return Box(min(c)//S,-((-max(c))//S))

    __rmul__=__mul__

    def recip(self):
        require(self.lo>0)
        return Box(S*S//self.hi,-((-S*S)//self.lo))

    def __truediv__(self,a):
        return self*box(a).recip()

    def __rtruediv__(self,a):
        return a*self.recip()

    def root(self):
        require(self.lo>=0)
        return Box(isqrt(self.lo*S),isqrt(self.hi*S)+1)

    def print(self,name,digits=19):
        require((self.hi-self.lo)*10**digits<S)
        show(name,Q(self.lo,S),Q(self.hi,S),digits)


def box(v):
    return v if isinstance(v,Box) else Box.exact(v)


def between(v,d):
    return Box((v-d)*S//1,-((-(v+d))*S//1))


def mv(A,z):
    return [dot(r,z) for r in A]


def quad(A,z):
    return dot(z,mv(A,z))


def enclosed_inverse(T,err):
    # T is the exact inverse of the surrogate; original entry error <= err.
    n=len(T)
    scale=max(sum(map(abs,row)) for row in T)
    r=scale*n*err
    require(r<1)
    rho=r*scale/(1-r)
    require(rho<Q(1,10**31))
    return [[between(x,rho) for x in row] for row in T]


def gram_inverse(matrix,err):
    d,Z=inverse(matrix)
    return enclosed_inverse([[Q(x*SCALE,d) for x in row] for row in Z],err)


def general_inverse(matrix,err):
    n=len(matrix)
    T=[row+[Q(i==j) for j in range(n)] for i,row in enumerate(matrix)]
    for i in range(n):
        k=max(range(i,n),key=lambda j:abs(T[j][i]))
        T[i],T[k]=T[k],T[i]
        require(T[i][i]!=0)
        T[i]=[x/T[i][i] for x in T[i]]
        for j in range(n):
            if j!=i:
                T[j]=[x-T[j][i]*y for x,y in zip(T[j],T[i])]
    return enclosed_inverse([r[n:] for r in T],err)


def adjacent_null(X):
    anchors=[10**6+Q(i*10**6,128) for i in (0,8,24,43,63,84,103,120,128)]
    G,err=gram_bounds(X+anchors)
    Z=[[(-1)**j*(G[j][9+i]+G[j][10+i]) for j in NODES] for i in range(8)]
    K=[[sum(G[9+i+a][9+j+b] for a,b in product((0,1),repeat=2))
        for j in range(8)] for i in range(8)]
    Kinv=general_inverse(K,4*err)
    for j in NODES:
        c=[between(row[j],2*err) for row in Z]
        require((between(G[j][j],err)-quad(Kinv,c)).hi < E*E*S)
    return [r[-1] for r in general_inverse(Z+[[Q(1)]*9],2*err)]


def optimal(H,sub,p):
    """Primal assignment by projection onto the shared five-dimensional space."""
    require(min(t.lo for t in p)>0)
    left=p[:2]+[0]*7
    right=[0]*7+p[-2:]
    def coordinates(y):
        h=mv(H,y)
        return [box(0)]*2+mv(sub[SHARED],[h[i] for i in SHARED])+[box(0)]*2
    def residual(y):
        z=coordinates(y)
        return quad(H,[a-b for a,b in zip(y,z)]).root()
    a,b=residual(left),residual(right)
    frac=a/(a+b)
    Pu,Pl=coordinates(p),coordinates(left)
    q=[l+t*frac-v for l,t,v in zip(left,Pu,Pl)]
    r=[w-v for w,v in zip(p,q)]
    require(min(t.lo for t in q[:7]+r[2:])>0)
    # Exactly zero by construction.
    r[:2]=[box(0)]*2
    c,d=quad(H,q).root(),quad(H,r).root()
    fee=c+d
    be=[x/c for x in mv(H,q)[:7]]+[x/d for x in mv(H,r)[7:]]
    # The two active faces have dual squared norm exactly 1 analytically.
    worst=max(quad(sub[J],[be[i] for i in J]).hi for J in SEVEN[1:-1])
    require(SEVEN[0]==tuple(range(7)) and SEVEN[-1]==tuple(range(2,9)))
    require(worst<S)
    B=quad(H,p).root()
    v=fee*fee-B*B-2*(a*b-dot(left,mv(H,[x-y for x,y in zip(right,coordinates(right))])))
    require(v.lo<=0<=v.hi and v.hi-v.lo<S//10**24)
    return fee,be,B


def boundary(matrix,err):
    high=0
    for J in combinations(NODES,8):
        M=restrict(matrix,J)
        A=Q(Bounds(M).unit()[0],COST_SCALE)
        inv=gram_inverse(M,err)
        C=sum(max(abs(x.hi),abs(x.lo)) for row in inv for x in row)
        b=box(Q(S,C)).root()
        require(E*S<b.lo<=b.hi<S//500)
        extra=b-(b*b-E*E).root()
        high=max(high,A+Q(extra.hi,S))
    require(high<Q(910,10**6))
    print("eight-face upper x 1e-12:",-((-high*10**12)//1))


def vertices(inverse_H):
    k=[sum(r) for r in inverse_H]
    require(min(z.lo for z in k)>0)
    M=sum(k)
    tau=E*E*M-1
    require(tau.lo>0)
    vs=[]
    for i in NODES:
        diag=inverse_H[i][i]/(k[i]*k[i])
        x=tau/(E+box(E*E-tau*diag).root())
        require(x.hi<(E*k[i]).lo)
        v=[(E*w-x*inverse_H[j][i]/k[i])/(E*M-x) for j,w in enumerate(k)]
        require(min(y.lo for y in v)>0)
        vs.append(v)
    return vs


def check(X,label):
    print(label,"nodes x 1e6:",X)
    mat=integer_gram(X)
    require(deletion_chain(mat)<950*10**9 and COST_SCALE==10**15)
    _,err=gram_bounds(X)
    boundary(mat,err)
    signed=[[(-1)**(i+j)*x for j,x in enumerate(row)] for i,row in enumerate(mat)]
    H=[[between(Q(v,SCALE),err) for v in row] for row in signed]
    inv=gram_inverse(signed,err)
    # Sign vectors are measured relative to alternation.
    largest=max(quad(inv,(1,)+row).hi for row in product((-1,1),repeat=8) if -1 in row)
    require(Q(largest,S)*E*E<1)
    sub={J:gram_inverse(restrict(signed,J),err) for J in (SHARED,)+SEVEN}
    p=adjacent_null(X)
    fee,be,B=optimal(H,sub,p)
    require(fee.lo>Q(104,10**5)*S)
    B.print("W-hidden original norm")
    fee.print("W worst projected loss")
    (fee-B).print("W-hidden true loss")
    # A valid upper on the true worst loss is not its value at the hidden mass.
    if label=='B':
        return
    V=vertices(inv)
    answers=[optimal(H,sub,v) for v in V]
    require(max(r[0].hi for r in answers[:8])<answers[8][0].lo)
    low,beta,_=answers[3]
    margin=min((dot(v,beta)-low).lo for i,v in enumerate(V) if i!=3)
    require(margin>Q(1,10**9)*S)
    require(low.lo>S*Q(104,10**5))
    if label=='C':
        require(low.lo>S*Q(10412825,10**10))
        require(fee.lo>S*Q(1041971,10**9))
    low.print("best orthogonal projection (vertex 4)")
    answers[8][0].print("worst orthogonal projection (vertex 9)")
    print("vertex support margin lower x 1e-14:",margin*10**14//S)


if __name__=='__main__':
    for X,label in zip(CASES+[EXTRA],"ABC",strict=True):
        check(X,label)
