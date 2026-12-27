"""Outward verification of the four scalar payments in five-credit.md."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt

ZERO, ONE = Q(0), Q(1)
U0, U1, U2 = Q('.36'), Q('.61'), Q('.79')
BASE = Q('1.001')
SCALE = 10**12


def ceil(x):
    return -(-x.numerator // x.denominator)


def upper(x):
    return Q(ceil(x*SCALE), SCALE)


@lru_cache(maxsize=None)
def marginal(h,w):
    t=min(h,ONE)
    value=Q('.5')-Q('.52')*t**2+Q('.152')*t**7
    if not w:
        return upper(value)
    other=(Q('.5')-Q('1.041')/6*w*w+Q('.0171')*w**7 if w<=1
           else Q('1.061')/(3*w)-Q('.009')/w**9)
    m=min(t,w)
    correction=(Q('.342')-Q('.152')*m**5)*m**3/w
    return upper(min(value,other-correction))


@lru_cache(maxsize=None)
def share(h,w):
    term=1-Q('.98')*min(h,Q('.5'))
    if not w:
        return upper(term)
    other=(1-Q('.509')*w+Q('.0163')*w**7 if w<=1 else Q('.514')/w)
    return upper(min(term,other-Q('.53')*min(h,Q('.65'),Q('.65')*w)**2/w))


def power_upper(n):
    # 143/128 = 1 + 1/16 + 1/32 + 1/64 + 1/128.
    if not n:
        return 0
    a=n
    for k in range(1,8):
        a=isqrt(a*SCALE)+1
        if k>=4:
            n=(a*n+SCALE-1)//SCALE
    return n


def surplus(f,j,amount,x):
    a,b=sorted((ceil(f*SCALE),ceil(j*SCALE)),reverse=True)
    price=a+isqrt(a*a+(73*b*b)//25)+1
    if price>SCALE or amount>2*x:
        return -1
    return SCALE-power_upper((SCALE+price+1)//2)-power_upper(ceil(amount*SCALE/(2*x)))


def cases(q,v,strong):
    yield [(ZERO,Q('.85')*min(q,v))]
    if strong:
        yield [(ZERO,Q('.883')*min(q,v/U2))]
    for l,h,den in ((U0,U1,Q('.641')),(U1,U2,Q('.883'))):
        row=[]
        for u in (l,v/q,h):
            if u<l or u>h:
                continue
            t=min(q,v/u)
            f=t*(BASE-u)/den
            amount=(Q('.882')*(t-f) if l==U0 else t*(u-Q('.118')))
            row.append((f,amount))
        yield row


def corners(row,j,t):
    # On each linear segment test j'=0, j'=min(j,amount/t).
    prev=None
    for f,amount in row:
        yield f,ZERO,amount
        if t*j<=amount:
            yield f,j,amount-t*j
        else:
            yield f,amount/t,ZERO
        if prev is not None:
            f0,a0=prev
            if a0<t*j<amount:
                yield f0+(f-f0)*(t*j-a0)/(amount-a0),j,ZERO
        prev=(f,amount)


def check(lo,hi,a,b):
    q=marginal(lo,a)
    j=marginal(lo/b,1/b)
    p=share(lo,a)
    assert q>0 and j>0 and p>0
    v=upper(hi*p/Q('.873')) if hi is not None else q
    x=lo/Q('.894')
    t=Q('.032')*a
    val=SCALE
    for row in cases(q,v,lo>=Q('.53')):
        for f,charge,amount in corners(row,j,t):
            gap=surplus(f,charge,amount,x)
            if gap<=0:
                return gap
            val=min(val,gap)
    return val


def run(refine):
    count=depth=0
    least=SCALE
    limits=[Q('.0001'),Q('.01'),Q('.1'),Q('.53'),ONE,None]
    stack=[(l,h,Q(0),Q(8),refine,0) for l,h in zip(limits,limits[1:])]
    while stack:
        l,h,a,b,k,dep=stack.pop()
        gap=check(l,h,a,b)
        if gap>0 and not k:
            least=min(least,gap)
            count+=1
            depth=max(depth,dep)
            continue
        if dep>54:
            raise ArithmeticError((l,h,a,b,gap))
        k-=int(gap>0)
        if h is not None and (h-l)*(1+a)>l*(b-a):
            mid=(l+h)/2
            stack.extend(((mid,h,a,b,k,dep+1),(l,mid,a,b,k,dep+1)))
        else:
            mid=(a+b)/2
            stack.extend(((l,h,mid,b,k,dep+1),(l,h,a,mid,k,dep+1)))
    print(count,'closed boxes; depth',depth,'minimum dual credit slack',least,'/',SCALE)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Do not disable assertions.')
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--refine',type=int,choices=(0,1,2),default=0)
    run(parser.parse_args().refine)
