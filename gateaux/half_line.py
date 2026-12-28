"""Arithmetic checks for the factorial dilation inverse. Python 3.10+, no dependencies."""
from fractions import Fraction as Q
from math import factorial
from functools import lru_cache


def require(ok):
    if not ok:
        raise ArithmeticError("verification failed")


def print_range(name, low, high, places=9):
    scale=10**places
    def fmt(n):
        a,b=divmod(abs(n),scale)
        return ("-" if n<0 else "")+str(a)+"."+str(b).zfill(places)
    require(low<=high)
    print(name,"["+fmt((scale*low)//1)+", "+fmt(-((-scale*high)//1))+"]")


@lru_cache(None)
def chi(n):
    if n==1:
        return 1
    for p in range(2,n+1):
        if n%p==0:
            return -chi(n//p)
    raise ArithmeticError


def power_range(n,a,d):
    # Rational enclosure of n**(a/d).
    scale=10**12
    target=n**a*scale**d
    lo,hi=0,scale
    while hi**d<=target:
        lo,hi=hi,hi*2
    while lo+1<hi:
        mid=(lo+hi)//2
        if mid**d<=target:
            lo=mid
        else:
            hi=mid
    require(lo**d<=target<hi**d)
    return Q(lo,scale),Q(hi,scale)


def phi(s):
    N=14
    tail=Q(N+1,N*factorial(N))
    low,high=-tail,tail
    for n in range(1,N+1):
        lo,hi=power_range(n,s.numerator,s.denominator)
        pair=[chi(n)*x/factorial(n) for x in (lo,hi)]
        low+=min(pair)
        high+=max(pair)
    print_range("Phi("+str(s)+")", low, high)
    return low,high


def checks():
    budget=Q(2,9)+Q(1,45)+Q(1,420)/(1-Q(5,9))
    require(budget==Q(1259,5040)<Q(1,4))
    require(Q(3,2)**100<2**59 and 2**3<Q(8,5)**5 and 3**3<2**5)
    require(Q(1,4)+Q(25,384)<Q(1,3))
    require(sum(Q(1,factorial(i)) for i in range(5))+Q(6,5*factorial(5))<Q(11,4))
    require(phi(Q(596,1000))[0]>0)
    require(phi(Q(597,1000))[1]<0)
    for rho,sign in [(Q(2534,1000),1),(Q(2535,1000),-1)]:
        hi=sum((-rho)**j/factorial(2**j) for j in range(5))
        lo=hi-rho**5/factorial(32)
        require(lo>0 if sign==1 else hi<0)
        print_range("A(-"+str(rho)+")",lo,hi,10)
    b=[Q(0),Q(1)]
    for n in range(2,257):
        ds=[d for d in range(2,n+1) if n%d==0]
        b.append(-sum(b[n//d]/factorial(d) for d in ds))
        primes=[p for p in ds if all(p%d!=0 for d in ds if d<p)]
        require(chi(n)*b[n]>=Q(3,4)*sum(abs(b[n//p])/factorial(p) for p in primes)>0)
    print("Inverse signs and recurrence checked for 1<=n<=256.")
    for k in range(1,9):
        require(abs(b[2**k])>=Q(3,8)**k)
        print_range("b_"+str(2**k),b[2**k],b[2**k],11)
    print("Lower bounds for the half-width 1/2 norm, target cos(x) on [1,8*2^m]:")
    for m in (20,40,60,80,100):
        j=0
        while 7*2**j<44*m:
            j+=1
        lower=power_range(2,149*m,250)[0]*Q(3,8)**j/38
        print("m =",m,"frequency",2**j,"norm >",lower//1)


if __name__=="__main__":
    checks()
