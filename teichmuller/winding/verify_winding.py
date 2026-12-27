"""Two half turns on a symmetric twice-punctured disk with circular holes.

Rigorous enclosures for the transition window; see transition.md.  All
decisions use fractions or directed integers. Standard library, Python 3.11+.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache

SCALE = 10**36
TERMS = 48


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def ceiling(x):
    return -(-x.numerator // x.denominator)


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __post_init__(self):
        require(self.lo <= self.hi, "reversed interval")

    def __add__(self, other):
        if not isinstance(other, Interval):
            other = Interval(other, other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if not isinstance(other, Interval):
            other = Interval(other, other)
        vals = [a*b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Interval(min(vals), max(vals))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if not isinstance(other, Interval):
            other = Interval(other, other)
        require(other.lo > 0, "nonpositive interval denominator")
        return self * Interval(Q(1)/other.hi, Q(1)/other.lo)

    def widen(self, error):
        return Interval(self.lo-error, self.hi+error)


def floor_fixed(x):
    return int(x.numerator*SCALE // x.denominator)


def series(x, alternating):
    # 0 <= x <= 1/3. Directed multiplication, geometric tail.
    require(0 <= x <= Q(1, 3), "series argument")
    a = floor_fixed(x)
    b = ceiling(x*SCALE)
    a2, b2 = a*a//SCALE, -(-b*b//SCALE)
    low = high = 0
    for i in range(TERMS):
        den = 2*i+1
        if alternating and i % 2:
            low -= -(-b//den)
            high -= a//den
        else:
            low += a//den
            high += -(-b//den)
        a = a*a2//SCALE
        b = -(-b*b2//SCALE)
    # b now bounds SCALE*x**(2*TERMS+1); 1/(1-x*x) < 2.
    return Interval(Q(low-2*b,SCALE), Q(high+2*b,SCALE))


LOG2 = 2*series(Q(1,3),False)
PI = 16*series(Q(1,5),True) - 4*series(Q(1,239),True)


@lru_cache(maxsize=2048)
def log_bounds(x):
    x = Q(x)
    require(x > 0, "log domain")
    n = x.numerator.bit_length() - x.denominator.bit_length()
    y = x / Q(2)**n
    if y < 1:
        n -= 1
        y *= 2
    require(1 <= y < 2, "log reduction")
    return n*LOG2 + 2*series((y-1)/(y+1),False)


def average(sign, function, d, eps, order, oscillation):
    # Neumann expansion (4), evaluated on the real diameter.
    @lru_cache(maxsize=None)
    def term(depth, point):
        require(abs(point) <= 1, "reflection escaped")
        z = d + eps*point
        if not depth:
            return function(z)
        t1 = eps*z/(1-d*z)
        t2 = -eps*z/(1+d*z)
        t3 = -eps/(d+z)
        def prev(x):
            return term(depth-1, x)
        return prev(t1)-prev(Q(0)) + sign*(prev(t2)-prev(t3))
    error = oscillation * (2*eps/d)**(order+1)
    return sum(term(n,Q(0)) for n in range(order+1)).widen(error)


def evaluate(eps, d, order=2):
    eps, d = Q(eps), Q(d)
    require(0 < eps <= Q(1,10**6) and eps <= (4*d)**3 and d**3 <= eps,
            "requires t/4 <= d <= t, t=eps**(1/3)<=.01")
    require(order >= 0, "negative reflection order")

    def potential(sign):
        def b(z):
            return log_bounds((1-d*z)/eps) + sign*log_bounds((1+d*z)/(d+z))
        return average(sign,b,d,eps,order,eps/d)
    plus, minus = potential(1), potential(-1)
    v = average(-1, lambda z: 4*series(z,True)/PI, d,eps,order,2*eps)
    symmetric = plus/4
    antisymmetric = minus/(2*(1+v))
    return symmetric, antisymmetric, 2*minus-(1+v)*plus

def decimal(n, digits):
    sign = '-' if n < 0 else ''
    a,b = divmod(abs(n),10**digits)
    return f"{sign}{a}.{b:0{digits}d}"


def show(bounds, digits):
    scale = 10**digits
    lo = bounds.lo*scale
    return ('[' + decimal(lo.numerator//lo.denominator,digits) + ', '
            + decimal(ceiling(bounds.hi*scale),digits) + ']')


def locate(k, refine):
    t = Q(1,10**k)
    eps = t**3
    order = 2+refine
    digits = 11+2*refine
    scale = 10**digits
    left, right = scale//4, scale
    def sign(j):
        for n in range(order, order+3):
            result = evaluate(eps,t*j/scale,n)[2]
            if result.hi < 0:
                return -1
            if result.lo > 0:
                return 1
        raise ArithmeticError(("sign unresolved",k,j))
    require(sign(left)<0 and sign(right)>0, "window")
    require(sign(scale//2)<0, "the leading root is not exact")
    while right-left>1:
        mid = (left+right)//2
        if sign(mid) < 0:
            left = mid
        else:
            right = mid
    require(sign(left)<0 and sign(right)>0, "bracket")
    dc = Interval(t*left/scale, t*right/scale)
    length = -log_bounds(eps)
    require(t*(1+t*length.hi/4) < 2*dc.lo and
            2*dc.hi < t*(1+t*length.lo/3), "finite bracket")
    exponent = Interval(-log_bounds(dc.hi).hi, -log_bounds(dc.lo).lo)/length
    s, a, _ = evaluate(eps,t,order)
    require(s.hi<a.lo, "tau=1/3")
    return dc,exponent,a-s


def constants():
    require(Q('3.14159')<PI.lo<PI.hi<Q('3.14160'), "Machin")
    require(Q('.69')<LOG2.lo<LOG2.hi<Q('.70'), "log2")
    L0 = -log_bounds(Q('0.000001'))
    require(L0.lo>13 and L0.hi<Q('14'), "L")
    require((Q('.5001'))**3<Q('.13') and
            1-Q('.01')**2*Q('.010001')**2>Q('.99'), "near touching")
    require(6*Q('.000001')+Q('.0001')/Q('1.9999')<Q('.001'), "central")
    require(4*Q('1.0001')/PI.lo < Q('1.31') and
            3*LOG2.lo-5*Q('.01')**2-Q('1.75')*Q('.14')-Q('.004')>1 and
            Q('.65')*13+3*log_bounds(Q('.4')).lo-Q('.204')>1, "small d")
    require(2*Q('.999995')/PI.hi>Q('.63') and L0.lo+log_bounds(Q('.36')).lo>12 and
            log_bounds(Q('2.6')).hi<1 and (Q('.63')*12-5)*Q('.2')>Q('.004'), "middle d")
    require(Q('.200001')/Q('1.799999')<Q('.12') and Q('.12')/Q('.88')**2<Q('.25'), "wall")
    d,r=Q('.01'),Q('.0004')
    require(2*(4*d*d+Q('.51'))/(1-r)<2 and
            2*(4*d*d+1)/(1-r)**2<3 and 3/(1-2*r)<4, "operator")
    require((4*d*d+Q('.5'))/(1-r)<1 and 2+8*r*r<3, "averages")
    require(1-4*d*d/(1-d*d)-3*r>Q('.99') and Q('2.97')-6*Q('.14')>2, "monotonicity")
    x = Q('1.047')
    require(1+Q('.14')/3 < x and x/2 < Q('.524') and
            32*d**3/13 < Q('.001') and 5*Q('.524')**2*d/13 < Q('.002') and
            (Q(4,3)-Q('1.32'))*13 > Q('.048'), "finite bracket errors")
    require(4*(Q('.5')-d*d-d*d/3)/PI.hi > Q('.63') and
            4*(Q('.524')+d*d)/PI.lo < Q('.67'), "finite bracket outer flux")
    require(Q('.75')-Q('.63')*Q('1.32')+Q('.001') < 0 and
            1/x-Q('.002')-Q('.67')*4/3-Q('.001') > 0, "finite bracket signs")


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--refine',type=int,choices=(0,1),default=0)
    args=parser.parse_args()
    constants()
    print("eps | d_c | tau_c | E_A-E_S at d=t")
    for k in (2,3,4,6):
        dc,exponent,difference=locate(k,args.refine)
        print("1e-"+str(3*k),show(dc,11+2*args.refine+k),
              show(exponent,11+2*args.refine),show(difference,11+2*args.refine),flush=True)
    print("PASS: rational brackets and constants. See transition.md for the proof.")
