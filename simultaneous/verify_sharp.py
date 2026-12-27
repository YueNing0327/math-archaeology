"""Exact checks of sharp.md. Python 3.9+, no dependencies.
Real-valued assertions in the note are proved analytically, not by testing.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations
from math import factorial
from random import Random


@lru_cache(maxsize=None)
def tests(n):
    def edge(i,j):
        return n*i+j
    out=[]
    for v in permutations(range(n)):
        k = v[-1]
        a,b = v[-3],v[-2]
        neg=tuple(edge(i,j) for h,i in enumerate(v[:-1]) for j in v[h+2:-1])
        neg+=tuple(edge(k,j) for j in v[1:-1])
        out.append((k,edge(b,v[0]),neg,edge(a,k),edge(k,b)))
    if len(out)!=factorial(n):
        raise AssertionError("number of orders")
    return out


def objective(n, q):
    denom=1
    for a in q:
        denom*=a.denominator if denom%a.denominator else 1
    weights=tuple(int(a*denom) for a in q)
    U=[0]*n
    M=0
    for k,closing,deduct,extra,minus in tests(n):
        L=weights[closing]-sum(weights[e] for e in deduct)
        U[k]=max(U[k],L)
        M=max(M,L,L+weights[extra]-weights[minus])
    return Q(M,denom), tuple(Q(a,denom) for a in U), Q(M-sum(U),denom)


def add(q,n,c,x):
    for i,j in zip(c,c[1:]+c[:1]):
        q[n*i+j]+=x


def lowest(n, floor):
    return [Q(0) if i==j else floor for i in range(n) for j in range(n)]


def build(n,t,u,v,floor=Q(0),mix=Q(1)):
    m=n-1
    k,r,p=m,m-1,m-2
    H=tuple(range(m))
    K=H[:-1]+(k,)
    q=lowest(n,floor)
    add(q,n,H,u)
    add(q,n,K,v)
    for c,j,b in ((H,k,mix),(K,r,1-mix)):
        add(q,n,c,t*b)
        if n==4:
            add(q,n,(p,j),t*b)
            add(q,n,(j,0),t*b)
        else:
            add(q,n,(p,j,0),t*b)
    return tuple(q)


def bound(n,total,floor):
    m=n-1
    c=4 if n==4 else 3
    x=(m*(m-1)//2-1)*floor
    s=total-n*m*floor
    if s<0:
        raise AssertionError("impossible floor")
    return max(0,s/m-x) if s<=2*m*x else x+(s-2*m*x)/(m+c)


def check(n,q):
    m=n-1
    c=4 if n==4 else 3
    total=sum(q)
    floor=min(q[n*i+j] for i in range(n) for j in range(n) if i!=j)
    M,U,delta=objective(n,q)
    if delta<0 or m*M+c*delta>total or delta>bound(n,total,floor):
        raise ArithmeticError((q,M,U,delta))
    return M,U,delta


def main():
    rng=Random(771)
    equality=floors=other=0
    for n in range(4,8):
        m=n-1
        c=4 if n==4 else 3
        mixes=(Q(0),Q(1,3),Q(1,2),Q(1)) if n==4 else (Q(1,3),)
        for mix in mixes:
            for t,u,v in ((Q(1),Q(0),Q(0)),(Q(3,5),Q(1,4),Q(2,7)),(Q(0),Q(2),Q(4))):
                q=build(n,t,u,v,mix=mix)
                M,U,delta=check(n,q)
                if (M,U[-1],U[-2],delta,sum(q))!=(t+u+v,u,v,t,m*(t+u+v)+c*t):
                    raise ArithmeticError(('extremizer',n,t,u,v,mix))
                equality+=1
            for floor in (Q(0),Q(1,11)):
                x=(m*(m-1)//2-1)*floor
                for s in (Q(0),m*x/2,m*x,m*x*Q(3,2),2*m*x,2*m*x+Q(5,7),Q(100)):
                    z=min(2*x,s/m)
                    q=build(n,(s-m*z)/(m+c),z/2,z/2,floor,mix)
                    M,U,delta=check(n,q)
                    if (sum(q),sum(U),M,delta)!=(s+n*m*floor,0,M,bound(n,sum(q),floor)):
                        raise ArithmeticError(('fixed floor',n,mix,floor,s))
                    floors+=1
        for _ in range(40):
            q=lowest(n,Q(rng.randrange(4),13))
            for _ in range(6):
                cycle=tuple(rng.sample(range(n),rng.randrange(2,n+1)))
                add(q,n,cycle,Q(rng.randrange(1,4),rng.randrange(1,6)))
            check(n,q)
            other+=1
    print(f'PASS: {equality} equality cases, {floors} fixed-floor cases, {other} rational mixtures.')


if __name__=='__main__':
    main()
