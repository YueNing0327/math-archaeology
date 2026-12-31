"""Independent finite checks. Exact probabilities, no floats in assertions."""
from fractions import Fraction as Q
from itertools import product,combinations,permutations
from math import comb
from pathlib import Path
import sys,json,random
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from stable import psd,budget,rate,escape,sharp,peak
from observe import setup,add,mul,scale,transpose,eye,analyze
from round30.equal.returnmap import power
def check(x,msg):
    if not x:raise ArithmeticError(msg)
def det(A):
    if not A:return Q(1)
    return sum((-1)**j*v*det([u[:j]+u[j+1:] for u in A[1:]]) for j,v in enumerate(A[0]) if v)
def minors(A):
    return all(det([[A[i][j] for j in C] for i in C])>=0 for r in range(1,len(A)+1) for C in combinations(range(len(A)),r))
def projected(doc,n):
    M,L,R,A,*_=setup(doc)
    return mul(mul(L,power(M['A'],n)),R),power(A['A'],n)
def reject(fn,*args):
    try:fn(*args)
    except ValueError:return 1
    raise ArithmeticError('bad data accepted')
def checks():
    counts={}
    for d in range(1,5):
        rng=random.Random(321+d)
        for i in range(130):
            X=[[Q(rng.randrange(-5,6),3) for k in range(d)] for j in range(d)]
            B=add(mul(X,transpose(X)),eye(d),Q(rng.randrange(-6,3),3))
            check(psd(B)==minors(B),'semidefinite')
    counts['psd']=520
    tested=windows=0
    for q in range(2,19):
        for t in range(q):
            x=Q(t,q)
            coeff=[comb(n,2)*x**(n-2) for n in range(2,2*q+8)]
            idx=[j+2 for j,c in enumerate(coeff) if c==max(coeff)]
            check(idx==peak(x),'peak')
            tested+=1
            for n,c in enumerate(coeff,2):
                u,v=rate(x,n)
                check(u<=c<=v,'direct power');windows+=1
    counts.update(rates=tested,powers=windows)
    tests=0
    for x in [Q(1,4),Q(1,2),Q(4,5),Q(99,100)]:
        for n in range(2,14):
            ratios=[]
            for z in [200,500,2000,8000]:
                step=Q(1,z);doc=sharp(x,step);eps=12*step**2
                check(budget(doc,x,eps)['peak_steps']==peak(x),'peak sharpness')
                u,v=projected(doc,n)
                actual=(u[1][1]-v[1][1])*Q(3,2)
                D=x-8*step
                polynomial=sum(comb(n,2*j)*D**(n-2*j)*eps**j for j in range(1,n//2+1))
                check(actual==polynomial,'power')
                ratio=actual/(comb(n,2)*x**(n-2)*eps)
                check(0<ratio<=1,'linear estimate')
                ratios.append(ratio);tests+=1
            check(ratios==sorted(ratios),'increasing')
    counts['approach']=tests
    examples=0
    for k in [2,3,4,6,10,20,100,10000]:
        for uniform in [False,True]:
            z=escape(k,uniform)
            a,b=z['models']
            check(not analyze(a)['exact'] and analyze(b)['exact'],'closure')
            for m,record in z['observations'].items():
                if int(m)>10000:continue
                (A,B),(C,D)=projected(a,int(m)),projected(b,int(m))
                check(B==C==D,'reference')
                l,u=map(Q,record['interval'])
                check(l<=A[1][1]-C[1][1]<=u,'direct stochastic projection')
                examples+=1
    counts['raw_probability_tests']=examples
    docs=sharp(Q(4,5),Q(1,10000))
    counts['rejected']=reject(budget,docs,Q(7,10))+reject(budget,docs,Q(4,5),Q(1,10000000))+reject(budget,docs,Q(1))
    slow=escape(10000)
    check(Q(slow['observations']['100']['interval'][1])<Q(5,10**9) and
          Q(slow['observations']['1000000000000']['interval'][0])>Q(9997,10000),'long horizon')
    return counts
if __name__=='__main__':print(json.dumps(checks(),indent=2))
