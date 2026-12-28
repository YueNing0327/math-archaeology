"""Sufficient nine-node test via concave scalar envelopes.

Python 3.10+. Pass nine increasing integer coordinates in units of 10^-6;
otherwise reuse the separated first example in verify_differences.py. No search.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys
from math import isqrt
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify_groups import integer_gram, restrict, inverse, SCALE
from verify_correlation import require

T=Q(1,1000)
P=10**14
EXAMPLE=[10**6+2500*j for j in (0,43,110,169,232,288,314,368,400)]
require(Q(2838567804,10**12)**2 < T*T+2*T/283)


def root(t,high=False):
    require(t>=0)
    return Q(isqrt((t.numerator*P*P)//t.denominator)+int(high),P)


def rounded(t,high=False):
    return Q(-((-t*P)//1) if high else (t*P)//1,P)


class Geometry:
    def __init__(self,g):
        # integer_gram verifies absolute inverse error <10^-20 for every submatrix.
        det,a=inverse(g)
        self.q=[[(u*SCALE*P)//det for u in row] for row in a]
        self.index=range(len(a))
        self.d=[root(Q(self.q[i][i]-1,P)) for i in self.index]
        self.d1=[root(Q(self.q[i][i]+2,P),True) for i in self.index]
        self.D=sum(self.d)
        require(min(self.d)>0)

    def ratio(self,z,i,j):
        lo=self.d[i]*(self.d[j] if j is not None else 1)
        hi=self.d1[i]*(self.d1[j] if j is not None else 1)
        return rounded(Q(z,P)/(lo if z>=0 else hi),True)

    def signed(self,s):
        n=len(s)
        v=[sum(u*t for u,t in zip(row,s))*s[i] for i,row in enumerate(self.q)]
        c0=Q(sum(v)-2*n*n,P)
        c1=Q(sum(v)+2*n*n,P)
        require(c0>0)
        w=[-self.ratio(2*n-t,i,None) for i,t in enumerate(v)]
        w_abs=[self.ratio(abs(t)+2*n,i,None) for i,t in enumerate(v)]
        R=[[self.ratio(self.q[i][j]*s[i]*s[j]+2,i,j) if i!=j else Q(1)
            for j in self.index] for i in self.index]
        return c0,c1,w,w_abs,R


def face(model,s):
    low,high,_,_,R=model.signed(s)
    rho=min(map(min,R))
    require(-1<rho<1)
    sigma=rounded((1+rho)/(1-rho),True)
    D=model.D
    M=D*D-high
    require(M>0)
    single=root(sigma,True)/(D+root(M))
    return sigma,D,sum(model.d1),low,M,single


def certify(full,sides,signs):
    c0,c1,w,w_abs,R=full.signed(signs)
    data=[face(m,signs[:i]+signs[i+1:]) for i,m in enumerate(sides)]
    single=max(row[-1] for row in data)
    if single>T:
        return None
    actions=[(Q(283),root(c1,True),0)]
    count=0
    while actions:
        l,h,depth=actions.pop()
        if h<=l:
            continue
        times=(l,h)
        A=[2*T*t+T*T*c0 for t in times]
        B=[t+T*c1 for t in times]
        chosen=[]
        for j,(sigma,D,D1,low,M,_) in enumerate(data):
            a=w[j]
            options=[[T*a]*2]
            if A[0]>=sigma and (a>=0 or A[0]-sigma>=T*T*a*a):
                options.append([root(v-sigma) for v in A])
            if all(t*t < M*(2*T*t+T*T*low) for t in times):
                # The exact denominator C+M equals w_j^2 + D_j^2;
                # for an upper bound use both endpoints of w_j.
                den=w_abs[j]**2+D1**2
                def trial(t,v):
                    b=t+T*(c0 if a>=0 else c1)
                    num=a*b+D*root(max(0,M*v-t*t))
                    return rounded(max(0,num)/den) if num>0 else T*a
                options.append([trial(t,v) for t,v in zip(times,A)])
            chosen.append(max(options,key=lambda u: (min(u)>0,sum(u))))
        ok=all(min(row)>0 for row in chosen)
        if ok:
            for k in (0,1):
                scores=[min([root(A[k])]+[chosen[j][k]/r for j,r in enumerate(row)
                                          if r>0]) for row in R]
                if sum(a*b for a,b in zip(full.d,scores))<=B[k]:
                    ok=False
        if ok:
            count+=1
        elif depth>=12:
            return None
        else:
            mid=(l+h)/2
            actions.extend([(l,mid,depth+1),(mid,h,depth+1)])
    return count


def run(nodes):
    require(len(nodes)==9)
    a=integer_gram(nodes)
    full=Geometry(a)
    sides=[Geometry(restrict(a,[j for j in range(9) if j!=i])) for i in range(9)]
    print("Numerators with denominator 10^6:",nodes)
    passed=0
    for k in range(9):
        s=[(-1)**(i+int(k>0 and i>=k)) for i in range(9)]
        count=certify(full,sides,s)
        tag="alternating" if k==0 else f"repeated edge {k}-{k+1}"
        if count is None:
            print(tag,": inconclusive")
        else:
            print(tag,": certified; scalar intervals =",count)
            passed+=1
    print("Eight-/nine-run sign classes certified:",passed,"of 9")
    if passed==9:
        print("Together with the previous seven-run theorem: all data, gap <= 0.001.")
    return passed


if __name__=="__main__":
    nodes=list(map(int,sys.argv[1:])) or EXAMPLE
    try:
        result=run(nodes)
    except ArithmeticError:
        if len(sys.argv)==1:
            raise
        print("Inconclusive: the inverse or sign bounds were too coarse.")
    else:
        if len(sys.argv)==1:
            require(result==9)
