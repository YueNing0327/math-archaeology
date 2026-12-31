"""A finite-field obstruction for TWO distinct integral Charlier zeros.
Lists are in ascending order, variable Y. No bounds on the roots or parameter.
"""
import json
from math import gcd, isqrt, comb
from collections import Counter

PRIMES = (3,5,7,7,11,13,11,41,19,61,79,67,41,31,67,137,73,151,89,167,
          101,71,107,167,181,263,241,181,257)

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def gcd_mod(a,b,p):
    a,b=a[:],b[:]
    while b:
        inv=pow(b[-1],-1,p)
        while len(a)>=len(b):
            c=a[-1]*inv%p
            i=len(a)-len(b)
            for j,x in enumerate(b):
                a[i+j]=(a[i+j]-x*c)%p
            trim(a)
        a,b=b,a
    return a

def specialize(n,a,p=None):
    pol=[0]*(n+1)
    derivative=[0]*(n+1)
    value,slope=1,0
    for j in range(n+1):
        h=(-1)**(n-j)*comb(n,j)
        pol[n-j]=h*value
        derivative[n-j]=h*slope
        value,slope=value*(a-j),slope*(a-j)+value
    if p:
        pol=[v%p for v in pol]
        derivative=[v%p for v in derivative]
    return trim(pol),trim(derivative)

def value_at_six(poly):
    return sum(x*6**j for j,x in enumerate(poly))

def special(n,a,b,g,p):
    if (n,a,b)!=(9,4,2):
        return False
    if not(len(g)==7 and not any(g[:5]) and (g[5]+6*g[6])%p==0):
        return False
    pa,da=specialize(n,a)
    pb,_=specialize(n,b)
    db=[i*x for i,x in enumerate(pb) if i]
    return (value_at_six(pa)==value_at_six(pb)==0 and
            value_at_six(da)*value_at_six(db)%p != 0)

def scan(n,p):
    if p<=n or any(p%i==0 for i in range(2,isqrt(p)+1)):
        raise ValueError('prime must exceed n')
    table=[specialize(n,a,p) for a in range(p)]
    counts=Counter()
    for a,(u,w) in enumerate(table):
        for b in range(a+1):
            g=gcd_mod(u,w if a==b else table[b][0],p)
            if len(g)<=2:
                counts['linear_or_less']+=1
                continue
            if b<a<n-1 and not any(g[:-1]):
                r,s=n-a,n-b
                if gcd(r,s)==1:
                    counts['coprime_orders']+=1
                    continue
                def tangent(j):
                    extra=0 if j==n else (n-j)*pow(j+1,-1,p)
                    return (n*pow(j-1,-1,p)+extra)*pow(j,-1,p)%p
                if tangent(r)!=tangent(s):
                    counts['different_slopes']+=1
                    continue
            if special(n,a,b,g,p):
                counts['mixed_at_six']+=1
                continue
            raise ArithmeticError(('unresolved',n,p,a,b,g))
    if sum(counts.values())!=p*(p+1)//2:
        raise ValueError('incomplete residue grid')
    return dict(n=n,p=p,pairs=p*(p+1)//2,by_reason=dict(counts))

if __name__=='__main__':
    if len(PRIMES)!=29:
        raise ValueError('orders 2 through 30 required')
    checks=[scan(n,p) for n,p in enumerate(PRIMES,2)]
    print(json.dumps(dict(total_pairs=sum(z['pairs'] for z in checks),checks=checks),indent=2))
