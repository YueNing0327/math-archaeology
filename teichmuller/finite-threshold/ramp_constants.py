"""Finite-dimensional transfer test, adapted from transfer_constants.py.

For all 5.0749 <= p <= 5.076, EPS=1/100.
At z<=3 use a=m=(1-EPS)(1-h), u=2-h-2*EPS*(1-h);
J includes EPS*(1+2*log(2)*(1-h)) bounded above by 0.024.
At z>=3 replace h,h2,k,s by their quotients by 1-EPS and apply
the old scalar inequalities with m=1-9h/8-21h2/16 in region II.

Run: python -B ramp_constants.py
           python -B ramp_constants.py --refine 1
The small and large tails are proved in the text. This checks 1/2 <= z <= 64
for the full stated interval of p, not just for an estimated root.
"""
import argparse
from fractions import Fraction as Q
from functools import lru_cache

SCALE = 10**32


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


def ceil_div(a, b):
    return -((-a)//b)


class I:
    """Closed interval with integer endpoints, in units of 1/SCALE."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        require(lo <= hi, "reversed interval")
        self.lo = lo
        self.hi = hi

    def __add__(self, x):
        x = interval(x)
        return I(self.lo+x.lo, self.hi+x.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, x):
        return self + (-interval(x))

    def __rsub__(self, x):
        return -self + x

    def __mul__(self, x):
        x = interval(x)
        vals = [a*b for a in (self.lo, self.hi) for b in (x.lo, x.hi)]
        return I(min(vals)//SCALE, ceil_div(max(vals), SCALE))

    __rmul__ = __mul__

    def __truediv__(self, x):
        x = interval(x)
        require(x.lo > 0, "denominator not positive")
        return self * I(SCALE**2//x.hi, ceil_div(SCALE**2,x.lo))

    def __rtruediv__(self, x):
        return interval(x) / self

    def low(self):
        return I(self.lo, self.lo)

    def high(self):
        return I(self.hi, self.hi)


def interval(x):
    if isinstance(x, I):
        return x
    if isinstance(x, int):
        return I(x*SCALE, x*SCALE)
    q = Q(x)*SCALE
    return I(q.numerator//q.denominator, ceil_div(q.numerator,q.denominator))


def log_core(num, den):
    # 2*atanh(num/den). Terms 0..39; remaining sum <= 2*(num/den)^81.
    require(0 <= 3*num <= den and den > 0, "log reduction")
    lo, hi = SCALE*num//den, ceil_div(SCALE*num, den)
    l2, h2 = SCALE*num**2//den**2, ceil_div(SCALE*num**2,den**2)
    left = right = 0
    for j in range(40):
        left += lo//(2*j+1)
        right += ceil_div(hi, 2*j+1)
        lo = lo*l2//SCALE
        hi = ceil_div(hi*h2, SCALE)
    return I(2*left,2*(right+hi))


# Notation in alternate.md: C here is c=log(2), D0 here is d=1/6;
# TAU is K=41/10. Inside slab(), D represents D_0 and K represents k.
C = log_core(1,3)


@lru_cache(None)
def log_point(x):
    require(x > 0, "log domain")
    a, b, power = x, SCALE, 0
    while a < b:
        a *= 2
        power -= 1
    while a >= 2*b:
        b *= 2
        power += 1
    return power*C + log_core(a-b,a+b)


def log_bounds(x):
    return I(log_point(x.lo).lo,log_point(x.hi).hi)


def exp_point(x):
    if x < 0:
        return 1 / exp_point(-x)
    require(x <= 64*SCALE, "exp reduction")
    lower = upper = tl = th = SCALE
    for j in range(1,40):
        tl = tl*x//(64*j*SCALE)
        th = ceil_div(th*x,64*j*SCALE)
        lower += tl
        upper += th
    upper += th  # for 0 <= y <= 1, tail after degree 39 <= last term
    for _ in range(6):
        lower = lower**2//SCALE
        upper = ceil_div(upper**2,SCALE)
    return I(lower,upper)


def power(x, exponent):
    t = exponent*log_bounds(x)
    return I(exp_point(t.lo).lo,exp_point(t.hi).hi)


P = I(interval("5.0749").lo,interval("5.076").hi)
G = 1-1/P
D0 = interval(Q(1,6))
A = 12*C
ALPHA = interval(".35")
B = power(A,P)
TAU = interval("4.1")
EPS = interval(".01")


@lru_cache(None)
def values(z):
    x = interval(z)
    t = power(1/x,P)
    U = power(1+t,G)
    Y = power((1+t)/(1+B*t),G)
    # h(t,g) = t*((1+1/t)^g-1)/g = integral_0^1 (1+v/t)^(g-1) dv.
    # It increases in both inputs. Preserve this dependency as z decreases.
    def secant(t0,g):
        return t0*(power(1+1/t0,g)-1)/g
    H = I(secant(t.low(),G.low()).lo, secant(t.high(),G.high()).hi)
    RA = power(1+1/(B*t),-G)
    return t,U,Y,H,RA


def positive_log_term(u, v):
    """Upper bound of u' log(u'/v') for 0<u'<=u, v'>=v."""
    return max(0, (u*log_bounds(u/v)).hi)


def slab(z0, z1, small):
    t0,U0,Y0,H0,RA0 = values(z0)
    t1,U1,Y1,H1,RA1 = values(z1)
    # t, U, h and rA decrease, Y increases, at each fixed exponent.
    t = I(t1.lo,t0.hi)
    U = I(U1.lo,U0.hi)
    Y = I(Y0.lo,Y1.hi)
    H = I(H1.lo,H0.hi)
    RA = I(RA1.lo,RA0.hi)
    z = I(interval(z0).lo,interval(z1).hi)
    h2 = ALPHA*A*(1-RA)*U/(G*z)
    J = (1-ALPHA)*U+ALPHA*Y  # 1-k
    K = 1-J
    s = t*(ALPHA*B*Y-1)
    if not small:
        # Prepay EPS times U*, then normalize the four coefficients.
        H, h2, K, s = (val/(1-EPS) for val in (H,h2,K,s))
        J = 1-K
    a = (1-EPS)*(1-H) if small else 1-H
    D = J-G*h2
    if min(a.lo,D.lo,H.lo,h2.lo,s.lo)<=0:
        return None
    extra = H*(1+D0)+TAU*h2
    # Logarithmic penalties. Negative upper bounds may be discarded.
    if small:
        # EPS*(1+2*C*(1-H)) <= .024 because H>0, C<.70.
        extra += interval(".024")
        u = (2-H-2*EPS*(1-H)).high()
    else:
        u = (2-H).high()
    amin, dmin = a.low(), D.low()
    if small:
        # max on b=0 or b=1 for the convex branch of C_b
        first = max(positive_log_term(u,amin)-(a*A).lo,
                    positive_log_term(u,amin+dmin))
        # For the other branch use the exact maximum of an upper envelope.
        v = 2*amin
        if (u-v).lo <= 0:
            return None
        ratio = (v*amin)/(dmin*(u-v))
        b = I(min(SCALE,ratio.lo),min(SCALE,ratio.hi))
        second = (u*log_bounds(u/(amin+dmin*b)) + v*log_bounds(b)).hi
        cost = max(0,first,second)
        gap = s.lo-extra.hi-cost
        return (gap,) if gap>0 else None

    # For b<=1/16 we still need the small-domain inequality.
    gap_small = s.lo-extra.hi-positive_log_term(u,amin)+(8*C*a).lo
    # All b>=1/16 (in fact all b in (0,1]): stronger m than requested.
    D = J-3*h2/2
    m = 1-9*H/8-21*h2/16
    u = 2-H-3*h2/2
    v = 2*m-3*h2/2
    monotone = v*(a+D)-u*D
    gap_large = s*(u-K)-u*K
    if min(gap_small,D.lo,m.lo,u.lo,v.lo,monotone.lo,(u-K).lo,gap_large.lo)<=0:
        return None
    return gap_small, monotone.lo, gap_large.lo


def verify(z0,z1,small,refine):
    stack = [(z0,z1,0,0)]
    leaves, depth, minimum = 0, 0, None
    while stack:
        left,right,level,added = stack.pop()
        result = slab(left,right,small)
        if result is not None and added>=refine:
            leaves += 1
            minimum = result if minimum is None else tuple(map(min,zip(minimum,result)))
            depth = max(depth,level)
            continue
        require(level<25,"unverified slab "+str((left,right)))
        middle=(left+right)/2
        extra = added + int(result is not None)
        stack.extend([(left,middle,level+1,extra),(middle,right,level+1,extra)])
    def show(raw):
        return str(raw//SCALE)+"."+str(raw%SCALE).rjust(32,"0")[:14]
    print("z in",z0,"..",z1,"leaves",leaves,"depth",depth,
          "lower margins",*(show(k) for k in minimum))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=[0,1,2], default=0)
    args = parser.parse_args()
    require(G.lo>interval(".8").hi and G.hi<interval(".81").lo,"gamma")
    require(C.lo>interval(".69").hi and C.hi<interval(".70").lo,"log 2")
    print("p in [5.0749, 5.076], epsilon=1/100; lower margins for prepaid bounds")
    verify(Q(1,2),Q(3),True,args.refine)
    verify(Q(3),Q(64),False,args.refine)
    print("PASS: finite z intervals only; see the note for both analytic tails.")


if __name__=="__main__":
    main()
