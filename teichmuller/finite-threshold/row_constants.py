"""Independent script for finite-rows.md section 8. Keep assertions enabled."""
if not __debug__:
    raise RuntimeError("Run Python without -O")

from fractions import Fraction as F
from functools import lru_cache

def hdiv(x, p, upper=True):
    k = int(p)
    r = p-k
    t = s = r*x
    for j in range(2, 7):
        t *= x*(j-1-r)/j
        s += t
    if upper:
        s += t*x/(1-x)
    return (1-1/p)*(1-(1-x)**k*(1-s))/x

def loglow(x):
    v = 1-x
    r = F(1,48)
    for j in range(47,0,-1):
        r = v*r+F(1,j)
    return r

def ediv(x):
    r=F(1)
    for j in range(12,1,-1):
        r=1+x*r/j
    return r

def glower(x, m, d):
    if d==0:
        t=(1-x)*loglow(x)+F(615,1000)
    else:
        r=loglow(x)+d/x
        if m==81:
            return r
        t=(1-x)*r
        if t <= (m-1)*F(69,100):
            return r*ediv(t/(m-1))
    u=t+F(69314,100000)
    val=u*ediv(u/m)-1
    return val if d==0 else val/(1-x)

def check(m,p,d,x,y):
    @lru_cache(None)
    def left(t):
        return hdiv(t,p)*(1-t if d==0 else 1)
    @lru_cache(None)
    def right(t):
        return glower(t,m,d)
    count=depth=0
    stack=[(x,y,0)]
    while stack:
        x,y,h=stack.pop()
        if left(x)<=right(y):
            count+=1
            depth=max(h,depth)
            continue
        assert h<25,(m,p,d,x,y,h,float(left(x)),float(right(y)))
        z=(x+y)/2
        stack.extend(((x,z,h+1),(z,y,h+1)))
    return count,depth

proofs=[(3,F(131,10),F(1,8),F(1,12)),(4,F(189,20),F(3,20),F(1,10))]
proofs.extend((i+1,F(203,40)+F(8,i)+F(14,i*i),F(1,6),F(11,100)) for i in range(4,80))
proofs.append((81,F(259,50),F(1,6),F(11,100)))
tot,dep=check(3,F(131,10),0,F(135,1000),F(170,1000))
for m,p,d,t in proofs:
    H=(1-t)*hdiv(t,p,False)
    if m<=4:
        assert (1+(H+1)/m)**m>4/t
    else:
        assert (1+H/(m-1))**(m-1)>2/t,(m,p)
    a=d/(d+F(694,1000))
    n,h=check(m,p,d,a,F(1))
    tot+=n
    dep=max(dep,h)
print(len(proofs),tot,dep)
