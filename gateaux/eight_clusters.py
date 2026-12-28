"""Eight freely populated windows around a high-gap eight-site configuration.
Rational arithmetic only. Python 3.10+. No external packages or proposal files.
Use --uniform for the independent example centred at 1+j/7 (j=0,...,7).
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from parallel_transport import kernel, D, ERR, N, F, curve_check
from verify_correlation import dot, positive_inverse, require, show

S=10**12
CENTRES=(1000000000000,1090999700146,1255134455346,1408468626780,
         1573820897062,1746967381239,1913422418180,2000000000000)
H=Q(46,10000)
UNIFORM=__name__=='__main__' and sys.argv[1:]==['--uniform']
if UNIFORM:
    S=7*10**12
    CENTRES=tuple(S+j*(S//7) for j in range(8))
    H=Q(1,400)
WIDTH=(H/2,)+6*(H,)+(H/2,)
A=(CENTRES[0]+int(H*S/2),)+CENTRES[1:7]+(CENTRES[-1]-int(H*S/2),)
ALL=tuple(range(8))
EPS=Q(ERR,D)
L2,L3=Q(16,5),Q(46)
EIGHT=Q(1,1004)
SEVEN=Q(997906800,10**12)


def sqrt_up(v):
    require(v>=0)
    return Q(isqrt((v.numerator*10**44)//v.denominator)+1,10**22)


def dx2(i,j):
    # Second derivative in the first argument only.
    a=2*S
    total=0
    for n in range(1,N+1):
        for m in range(1,N+1):
            u=(n*i-m*j)**2
            num=2*n*n*S*S*a*a*(3*u-a*a)
            total+=D*num//((a*a+u)**3*F[n]*F[m])
    return total


def gram(order):
    return [[Q(dx2(i,j) if order==-2 else kernel(i,j,S,order),D)
             for j in A] for i in A]


G,X,Y,Z=[gram(d) for d in (0,-1,1,-2)]
ZZ=[Q(kernel(i,i,S,2),D) for i in A]


def row_times(v,a):
    return [dot(v,col) for col in zip(*a)]


def block(a,ids):
    return [[a[i][j] for j in ids] for i in ids]


def residual(G,X,Y,K):
    # Gram of derivative minus trial linear combination before kernel error.
    KG=[row_times(row,G) for row in K]
    return [[Y[i][j]-dot(k,X[j])-dot(l,X[i])+dot(KG[i],l)
             for j,l in enumerate(K)] for i,k in enumerate(K)]


def trial(X,inv):
    return [[Q(round(v*S),S) for v in row_times(row,inv)] for row in X]


def supnorm(row):
    return sum(map(abs,row))


def homogeneous():
    inv=positive_inverse(G)
    K=trial(X,inv)
    T=trial(Z,inv)
    R=residual(G,X,Y,K)
    signs=[(-1)**i for i in ALL]
    a=row_times(signs,inv)
    norm=sqrt_up(dot(a,signs)+EPS*supnorm(a)**2)
    sep=Q(10)
    defect=Q(0)
    correction=Q(0)
    for i,h in enumerate(WIDTH):
        first=sqrt_up(R[i][i]+EPS*(1+supnorm(K[i]))**2)
        k=T[i]
        second=sqrt_up(ZZ[i]-2*dot(k,Z[i])+dot(k,row_times(k,G))
                       +EPS*(1+supnorm(k))**2)
        d=h*first+h*h*second/2+h**3*L3/6
        b=(1-EPS*supnorm(a)-h*(abs(dot(X[i],a))+EPS*supnorm(a)))/norm-L2*h*h/2
        defect=max(defect,d)
        sep=min(sep,b)
        correction=max(correction,sqrt_up(b*b+d*d)-b)
    require(sep>0)
    fee=EIGHT+correction
    print("Alternating single-sign windows")
    show("Separation lower bound",sep,sep,14)
    show("Largest orthogonal remainder upper bound",defect,defect,14)
    show("One deletion plus length correction",fee,fee,14)
    return fee


def inverse_comparison(A):
    n=len(A)
    B=[[Q(int(i==j))-A[i][j] for j in range(n)]+[Q(int(i==j)) for j in range(n)]
       for i in range(n)]
    for i in range(n):
        p=B[i][i]
        require(p>0)
        B[i]=[v/p for v in B[i]]
        for j in range(n):
            if j!=i:
                B[j]=[a-B[j][i]*b for a,b in zip(B[j],B[i])]
    inv=[r[n:] for r in B]
    require(min(map(min,inv))>=0)
    return inv


@lru_cache(None)
def local(ids):
    g,x,y=[block(m,ids) for m in (G,X,Y)]
    h=[WIDTH[j] for j in ids]
    k=trial(x,positive_inverse(g))
    residual_gram=residual(g,x,y,k)
    inv=inverse_comparison([[d*abs(a) for a in row] for d,row in zip(h,k)])
    error=[d*sqrt_up(residual_gram[j][j]+EPS*(1+supnorm(row))**2)+L2*d*d/2
           for j,(d,row) in enumerate(zip(h,k))]
    return h,k,residual_gram,inv,error


@lru_cache(None)
def seven(seq):
    # Positions in seq occur in alternating order. A global reversal is immaterial.
    ids=tuple(sorted(set(seq)))
    size=len(ids)
    pairs=[i for i,j in enumerate(ids) if seq.count(j)==2]
    if not pairs:return Q(1)
    h,k,R,inv,error=local(ids)
    signs=[(-1)**seq.index(j) for j in ids]
    unit=[signs[j]/h[j] for j in pairs]
    z=row_times(unit,positive_inverse(block(R,pairs)))
    base=dot(z,unit)
    require(base>0)
    w=[Q(0)]*size
    for j,v in zip(pairs,z):
        w[j]=Q(round(S*v/base),S)
        if w[j]*signs[j]<=0:return Q(1)
    c=row_times(w,k)
    upper=row_times(list(map(abs,c)),inv)
    mass=Q(0)
    for i in range(size):
        if i in pairs:
            if h[i]*upper[i]>abs(w[i]):return Q(1)
            mass+=abs(w[i])/h[i]
        else:
            lower=signs[i]*c[i]-(upper[i]-abs(c[i]))
            if lower<0:return Q(1)
            mass+=lower
    require(mass>0)
    fixed=sqrt_up(dot(w,row_times(w,R))+EPS*(supnorm(c)+supnorm(w))**2)
    motion=L2*H**2/4+L3*H**3/6
    return (fixed+dot(upper,error))/mass+motion


def mixed():
    high=Q(0)
    counts=[0]*5
    for occ in product(range(3),repeat=8):
        if sum(occ)!=8 or 2 not in occ:continue
        seq=tuple(i for i,count in enumerate(occ) for _ in range(count))
        val=min(seven(seq[:7]),seven(seq[1:]))
        counts[occ.count(2)]+=1
        if val>high:high,at=val,occ
    require(counts==[0,56,420,560,70])
    print("Two-point windows 1/2/3/4, cases",counts[1:],"total",sum(counts))
    print("Largest upper at occupancy",at)
    show("Seven-term mixture norm upper bound",high,high,14)
    triple=L2*H**2/2
    show("Three in one window: norm upper bound",triple,triple,14)
    return 2*max(high,triple)


def main():
    require(sys.argv[1:] in ([],['--uniform']))
    require(S*H%2==0 and D==10**36 and N==34 and EPS==Q(1,10**30))
    require(all(x+2*H*S<y for x,y in zip(CENTRES,CENTRES[1:])))
    require(A[0]-WIDTH[0]*S==S and A[-1]+WIDTH[-1]*S==2*S)
    curve_check()
    print('Centres 1 + j/7, j=0,...,7' if UNIFORM else 'Original window centres in 1e-12: '+str(CENTRES))
    print('Radius before clipping:',H)
    upper=max(homogeneous(),mixed(),SEVEN)
    show('All-data upper bound on the union',upper,upper,14)
    require(upper<Q(9995,10**7))


if __name__=='__main__':
    main()
