from fractions import Fraction as F
from math import isqrt
from functools import lru_cache
N = 4096
@lru_cache(None)
def peak(c):
    lo,hi=0,N
    while hi-lo>1:
        k=(lo+hi)//2
        if F(17,2)**2*(1-F(k,N))**17 >= c*c: lo=k
        else: hi=k
    return F(lo,N),F(hi,N)

@lru_cache(None)
def high(v,c):
    d,e=peak(c)
    a=v**3
    x=1-min(a,e)
    r=F(isqrt((x.numerator<<64)//x.denominator),1<<32)
    return F(17,19)*(1-x**9*r)-c*min(a,d)

def verify():
    stack=[(F(1,4),F(1),F(1,4),F(1),0)]
    n=0
    depth=0
    while stack:
        l,r,u,v,k=stack.pop()
        if u>r: continue
        l,v=max(l,u),min(v,r)
        c=F(1) if r<=F(5,8) else F(7,10)
        h=high(v,c)
        top=(1-l**3)*h+c/4*max(0,l**3+h/c-1)**2
        q=min(1,r**3+3/r-4)
        bot=3*u*u*(1+F(259,1000)*(u/r)**3)+v**3*(l**3-4)+max(0,l**3-v**3)*q
        if top<=bot:
            n+=1
            depth=max(k,depth)
            continue
        assert k<45,(l,r,u,v,top,bot)
        if r-l>=v-u:
            m=(l+r)/2
            stack.extend(((l,m,u,v,k+1),(m,r,u,v,k+1)))
        else:
            m=(u+v)/2
            stack.extend(((l,r,u,m,k+1),(l,r,m,v,k+1)))
    print(n,depth)
assert 17**19*2**2*25**19 < 21**21*16**19
assert 1259**3 < 2*1000**3
verify()

def univariate():
    stack=[(F(1,4),F(1),0)]
    n=depth=0
    while stack:
        l,r,k=stack.pop()
        c=(F(9,10) if r<=F(3,4) else F(3,4) if r<=F(17,20)
           else F(13,20) if r<=F(19,20) else F(59,100))
        assert c**4*r**3*(1+r**3)**3 <= 1
        h=high(r,c)
        top=(1-l**3)*h+c/4*max(0,l**3+h/c-1)**2
        bot=F(1,4)+l**3*max(0,r**3+3/r-4)
        if top<=bot:
            n+=1
            depth=max(k,depth)
            continue
        assert k<40,(l,r,top,bot)
        m=(l+r)/2
        stack.extend(((l,m,k+1),(m,r,k+1)))
    print(n,depth)
univariate()

from fractions import Fraction as F
ends=[F(0),F(3,4),F(4,5),F(17,20),F(9,10),F(1)]
bounds=[F(4,25)+F(179,200)*(v/4+(F(16,25)*v+F(1,4))*(1-u**10))
        for u,v in zip(ends,ends[1:])]
assert max(bounds)<1
print(max(bounds))
