"""Nine vertices, all 36 codimension-two contacts; Python 3.10+, exact rational checks."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, isqrt

def require(ok):
    if not ok:
        raise ArithmeticError("rational check failed")

def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))

def gram(v,w):
    # Coordinates in R + R + R^7, with the last block having zero sum.
    return Q(21,5)*v[0]*w[0]+v[1]*w[1]+Q(105,2)*dot(v[2:],w[2:])

def main():
    V=[[j,2]+[0]*7 for j in (1,-1)]
    V+=[[0,-1]+[int(i==j)-Q(1,7) for j in range(7)] for i in range(7)]
    p=[Q(1,6)]*2+[Q(2,21)]*7
    require(sum(p)==1 and all(dot(p,row)==0 for row in zip(*V)))
    G=[[gram(v,w) for w in V] for v in V]
    # Covariance in the raw coordinate basis, after restoring the squared scales.
    for i,j in combinations(range(9),2):
        val=dot(p,[v[i]*v[j] for v in V])
        require(val==(-Q(2,147) if i>=2 else 0))
    diag=[dot(p,[v[i]**2 for v in V]) for i in range(9)]
    require(Q(21,5)*diag[0]==Q(7,5) and diag[1]==2)
    require(all(Q(105,2)*d==Q(30,7) for d in diag[2:]))
    require(Q(105,2)*Q(2,147)==Q(5,7))
    print("Mean zero; covariance: 7/5, 2, 5 (x6).")

    # Each contact q has (Gq)_i=1 throughout the selected support.
    # This also minimizes over its full affine hull.
    avg=[0]*9
    count=[0,0,0]
    for J in combinations(range(9),7):
        r=sum(i<2 for i in J)
        count[r]+=1
        x=[Q(0),Q(5,17),Q(1,2)][r]
        q=[Q(0)]*9
        for i in J:
            q[i]=x/r if i<2 else (1-x)/(7-r)
        require(min(q)>=0 and sum(q)==1)
        require(all(dot(G[i],q)==1 for i in J))
        weight=[Q(1,3),Q(0),Q(2,3*comb(7,5))][r]
        avg=[x+weight*y for x,y in zip(avg,q,strict=True)]
    require(count==[1,14,21] and avg==p)
    print("Contacts by type:",count,"; unbiased contact mixture, cost = 1.")
    ha,hb,h=Q(15,100),Q(18,1000),Q(6,100)
    a,b=Q(5,7),Q(1,5)
    require(2*a/(1+a)+7*b/(1+b)==2 and 7*a*b/2==Q(1,2))
    paid=ha/a+6*hb/b+2*h
    require(paid==Q(87,100))
    require(ha+6*hb+h==Q(318,1000)>Q(2,7))
    require(6*isqrt(hb*10**12//1)+isqrt(h*10**12//1)>10**6)
    print("s_7(H) > 1; trace = 159/500 > 2/7; paid =",paid)
    print("Double deletion fails by",1-paid)

if __name__=='__main__':
    main()
