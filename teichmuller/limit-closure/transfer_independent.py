"""Independent 1D rational and dyadic-root proof of the transfer inequalities.

Run with Python -B. Finite verification uses Z=z^p, not z or b,b'.
The two unbounded tails are proved separately at the end of this file.
"""
from fractions import Fraction as Q
from math import isqrt
from functools import lru_cache


def check(value, label):
    if not value:
        raise ArithmeticError(label)


SCALE=10**22
BITS=18
DEN=2**BITS
P0,P1=Q('5.07494'),Q('5.07495')
G0,G1=1-1/P0,1-1/P1
L2,H2=Q('.69314718'),Q('.69314719')
A0,A1=12*L2,12*H2
K0,K1=Q(46600),Q(46700)
ALPHA=Q(7,20)
D0=Q(1,6)


def down(x):
    return x.numerator//x.denominator


def up(x):
    return -down(-x)


@lru_cache(maxsize=4096)
def power(x,exponent,upper):
    # Return an outward integer bound for SCALE*x^exponent.
    check(x>0 and exponent>=0,"power domain")
    numerator=(up if upper==(x>=1) else down)(exponent*DEN)
    whole,frac=divmod(numerator,DEN)
    rounding=up if upper else down
    value=rounding(SCALE*x**whole)
    base=rounding(SCALE*x)
    for i in range(BITS-1,-1,-1):
        base=isqrt(base*SCALE)+int(upper)
        if (frac>>i)&1:
            value=(value*base+int(upper)*(SCALE-1))//SCALE
    return Q(value,SCALE)


def log_one_to_two(x):
    # Keep the first nine positive atanh terms.
    check(1<=x<=2,"log domain")
    v=(x-1)/(x+1)
    return sum(2*v**(2*k+1)/(2*k+1) for k in range(9))


def log_lower(x):
    check(x>0,"positive log input")
    e=x.numerator.bit_length()-x.denominator.bit_length()
    if x<Q(2)**e:
        e-=1
    return log_one_to_two(x/(Q(2)**e))+e*(L2 if e>=0 else H2)


def min_prod(lo,hi,v):
    return min(lo*v,hi*v)


def enclosures(l,r):
    # h=((1+Z)^gamma-1)/(gamma Z), decreasing in Z by concavity.
    h0=(power(1+r,G0,False)-1)/(G1*r)
    h1=(power(1+l,G1,True)-1)/(G0*l)
    # T=(1+1/Z)^gamma, H=((Z+1)/(Z+A^p))^gamma, decreasing/increasing
    t0=power(1+1/r,G0,False)
    t1=power(1+1/l,G1,True)
    H0=power((l+1)/(l+K1),G1,False)
    H1=power((r+1)/(r+K0),G0,True)
    z0=power(l,1/(P1 if l>=1 else P0),False)
    z1=power(r,1/(P0 if r>=1 else P1),True)
    v1=ALPHA*A1*t1*(1-1/power(1+r/K0,G1,True))/(G0*z0)
    v0=ALPHA*A0*t0*(1-1/power(1+l/K1,G0,False))/(G1*z1)
    # s=(alpha A^p H-1)/Z; H has a positive lower bound.
    s0=(ALPHA*K0*H0-1)/r
    w0=(1-ALPHA)*t0+ALPHA*H0   # 1-k
    w1=(1-ALPHA)*t1+ALPHA*H1
    check(h0<=h1 and v0<=v1 and s0>0,"enclosure order")
    return h0,h1,v0,v1,s0,w0,w1


def verify(l,r,stronger=False):
    h0,h1,v0,v1,s0,w0,w1=enclosures(l,r)
    if h1>=1:
        return None
    a0,a1=1-h1,1-h0
    Dlo,Dhi=w0-G1*v1,w1-G0*v0
    u0,u1=1+a0,1+a1
    if Dlo<=0:
        return None
    base=s0-Q(7,6)*h1-Q(41,10)*v1
    # b<=1/16: C_b >= 11/2. u log(a/u) increases in a.
    tiny=base+u0*log_lower(a0/u0)+Q(11,2)*a0
    if tiny<=0:
        return None
    regular=Q(99)
    if l<264:
        # C_b = -2 log b in [1/16,1]; apply weighted AM-GM on a+Db.
        r1=base+min_prod(h0,h1,log_lower(a0/h1))
        r1+=2*min_prod(a0,a1,log_lower(Dlo/(2*a1)))
        regular=r1
        # Alternatively, if the minimizer in b is the right endpoint:
        if 2*a0*(a0+Dlo)>=u1*Dhi:
            r2=base+min_prod(u0,u1,log_lower((a0+Dlo)/u1))
            regular=max(regular,r2)
        if regular<=0:
            return None
    endpoint=Q(99)
    if r>263:
        Dlo,Dhi=w0-Q(3,2)*v1,w1-Q(3,2)*v0
        m0=1-h1*(1+1/A0)-Q(3,2)*v1*(Q(1,2)+3/A0)
        if stronger:
            m0=1-Q(9,8)*h1-Q(21,16)*v1
        u0,u1=2-h1-Q(3,2)*v1,2-h0-Q(3,2)*v0
        if min(Dlo,m0,u0)<=0 or 1-w0>Q(8,25)*u0:
            return None
        endpoint=(2*m0-Q(3,2)*v1)*(a0+Dlo)-u1*Dhi
        if endpoint<=0:
            return None
    return tuple(down(x*10**9) for x in (tiny,regular,endpoint))


def main(stronger=False):
    L=log_one_to_two(Q(2))
    check(L2<L<L+2*Q(1,3)**19/(19*(1-Q(1,9)))<H2,"ln2")
    check(power(A0,P0,False)>K0 and power(A1,P1,True)<K1,"A^p")
    check(power(Q(3),P0,False)>263 and power(Q(3),P1,True)<264,"3^p")
    check(power(Q(24),P1,True)<2**24,"24^p")
    check(G1*(1+Q(8,25)/(2*(1-Q(8,25))))<1,"log endpoint")
    check(A0>8 and 8*L2>Q(11,2) and 8*H2*16/15<A0,"b split")
    # Tiny tail: Z<=0.1, use a >= 0.08 Z and u in [1,2].
    check((1-G1)/(2*Q("1.1")**2)>Q(".08") and ALPHA*A0>Q("2.9"),"tiny a,s")
    check(ALPHA*A1*Q("1.1")/K0<Q(".0001"),"tiny h2")
    check(1-ALPHA-G1*Q(".0001")>Q(".64"),"tiny D")
    check(Q(7,6)+Q("4.1")*Q(".0001")<Q("1.17") and 19-Q("1.17")-2*8*H2>0,
          "tiny gap")
    # Large tail: Z>=2^24, z>=24.
    check(1+Q(1,2**24)<Q("1.01"),"large T")
    H,V=Q(".053"),Q(".154")
    check(1/(G0*24)<H and ALPHA*A1*Q("1.01")/(G0*24)<V,"large h,h2")
    MM=1-Q(9,8)*H-Q(21,16)*V
    UU=2-H-Q(3,2)*V
    AA=1-H
    check(1-ALPHA-Q(3,2)*V>Q(".4") and A0>8 and MM>0,"large D,m")
    check(2*MM-Q(3,2)*V>2*Q("1.01")/(AA+Q("1.01")) and ALPHA<Q(".32")*UU,
          "large b=1 and monotonicity")
    check(Q(11,2)*AA>H*Q(7,6)+V*Q("4.1")+2 and 2/AA<Q(5,2),"large small-b")
    sequence=[Q(1,10),Q(1,8)]+sorted([Q(2)**k for k in range(-2,25)]+[Q(263),Q(264)])
    cells=list(zip(sequence,sequence[1:]))
    minima=[10**15]*3
    count=0
    while cells:
        l,r=cells.pop()
        values=verify(l,r,stronger)
        if values is None:
            check((r-l)/l>Q(1,2**18),"refinement guard")
            mid=(l+r)/2
            cells.extend(((l,mid),(mid,r)))
        else:
            count+=1
            minima=[min(v,m) for v,m in zip(values,minima)]
    print("stronger m:",stronger,count,"cells, lower margins scaled by 10^9:",*minima)
    check(all(x>0 for x in minima),"positive")


if __name__=='__main__':
    main()
    main(True)

# Analytic tails. For Z<=1/10, a>= (1-G1)Z/[2(1+Z)^2] >=.08Z,
# s>1.9/Z, v=h2<=alpha*A1*(1+Z)/K0 <.0001, D>.64, 1<=u<=2.
# Both b regimes satisfy gap >=1.9/Z -1.17 -2 log(25/Z)>0
# (decreasing, log 250 <8 log2). For Z>=2^24, z>=24, T<=1.01,
# h<=1/(gamma z)<.053, v<=alpha*A1*T/(gamma z)<.154, 0<s;
# both D>.4, D<=1.01. Thus a>.947, m_large>.738, u_large>1.71,
# 2m_large - 1.5v>1.24 >2*1.01/(.947+1.01).
# k/u<.32, and the small-b small-domain bound holds by log(2/.947)<1.
# The b=1 endpoint of the large-domain formula follows globally from
# k[1+(1-gamma)/Z]<=gamma*s and -log(1-x)<=x+x*x/(2*(1-x)).
