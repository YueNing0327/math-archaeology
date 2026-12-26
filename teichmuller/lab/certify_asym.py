"""Certified fixed-circle two-point example. Python >=3.10, standard library.

python -B certify_asym.py [--grid 16384]
Standalone: no stored samples or floating-point operations. For the geometric
proof and the distinction between bounds and an exact value, see certify_asym.md.
"""
from fractions import Fraction
from math import factorial, isqrt
import argparse


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


S = 10**30


class Bounds:
    """Endpoints are signed integers in units 1/S. Denominators must be positive."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi

    def __add__(self, other):
        if isinstance(other, int):
            return Bounds(self.lo + S * other, self.hi + S * other)
        return Bounds(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Bounds(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if isinstance(other, int):
            if other < 0:
                return Bounds(self.hi * other, self.lo * other)
            return Bounds(self.lo * other, self.hi * other)
        corners = (self.lo*other.lo, self.lo*other.hi,
                   self.hi*other.lo, self.hi*other.hi)
        return Bounds(min(corners)//S, -((-max(corners))//S))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, int):
            check(other > 0, "nonpositive divisor")
            return Bounds(self.lo//other, -((-self.hi)//other))
        check(other.lo > 0, "positive divisor required")
        return self * Bounds(S*S//other.hi, -((-S*S)//other.lo))

    def square(self):
        smallest = 0 if self.lo <= 0 <= self.hi else min(self.lo**2, self.hi**2)
        return Bounds(smallest//S, -((-max(self.lo**2, self.hi**2))//S))

    def sqrt(self):
        check(self.lo >= 0, "negative square root")
        return Bounds(isqrt(self.lo*S), isqrt(self.hi*S)+1)

    def __str__(self):
        return "[" + decimal(self.lo) + ", " + decimal(self.hi, True) + "]"


def decimal(raw, up=False, digits=12):
    scale = S // 10**digits
    x = -((-raw)//scale) if up else raw//scale
    return ("-" if x < 0 else "") + f"{abs(x)//10**digits}.{abs(x)%10**digits:0{digits}d}"


def val(x):
    f = Fraction(x) * S
    return Bounds(f.numerator//f.denominator, -((-f.numerator)//f.denominator))


def pm(error):
    return Bounds(-error.hi, error.hi)


ONE, ZERO = val(1), val(0)


def atan_small(x):
    check(x.lo >= 0 and x.hi <= S//2, "atan outside range")
    xx = x.square()
    p = x
    result = ZERO
    for k in range(52):
        result += (-1)**k * p/(2*k+1)
        p *= xx
    return result + Bounds(0, (p/105).hi)


PI = 16 * atan_small(ONE/5) - 4 * atan_small(ONE/239)
PERIOD = 2*PI
TRIG_ERROR = pm(val(Fraction(4**45, factorial(45))))


def unit(x):
    """Enclose exp(i*x) for |x| <= 4 by Taylor with Lagrange remainder."""
    check(max(-x.lo, x.hi) <= 4*S, "trigonometric input outside range")
    xx = x.square()
    sn = cs = ONE
    for j in range(44, 0, -2):
        sn = 1 - xx*sn/(j*(j+1))
        cs = 1 - xx*cs/(j*(j-1))
    return cs + TRIG_ERROR, x*sn + TRIG_ERROR


def exp_positive(x):
    check(0 <= x.lo <= x.hi <= 10*S, "exponential outside range")
    y = ONE
    for j in range(80, 0, -1):
        y = 1 + y*x/j
    return y + Bounds(0, val(Fraction(3**10 * 10**81, factorial(81))).hi)


def agm(x):
    check(x.lo > 0 and x.hi <= S, "invalid AGM seed")
    a, b = ONE, x
    for _ in range(9):
        a, b = (a+b)/2, (a*b).sqrt()
    return Bounds(b.lo, a.hi)


def add(z, w):
    return z[0]+w[0], z[1]+w[1]


def sub(z, w):
    return z[0]-w[0], z[1]-w[1]


def scale(x, z):
    return x*z[0], x*z[1]


def prod(z, w):
    return z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0]


def conj(z):
    return z[0], -z[1]


def norm2(z):
    return z[0].square()+z[1].square()


def divide(z, w):
    return scale(ONE/norm2(w), prod(z, conj(w)))


E = ONE, ZERO


def phi(p, z):
    return divide(sub(z, p), sub(E, prod(conj(p), z)))


def single(p, z):
    r = norm2(phi(p, z)).sqrt()
    mu = PI * agm((1-r.square()).sqrt()) / (2*agm(r))
    e = exp_positive(mu)
    return ((e+1)/(e-1)).square()


def target_normalization(p, q):
    v = phi(q, p)
    r = norm2(v).sqrt()
    b = r / (1 + (1-r.square()).sqrt())
    rotation = scale(ONE/r, conj(v))
    # N(z)=phi_b(rotation*phi_q(z))=omega*phi_c(z).
    numerator = add(rotation, scale(b, conj(q)))
    c = divide(add(prod(rotation, q), (b, ZERO)), numerator)
    omega = divide(numerator, add(E, scale(b, prod(rotation, q))))
    w = prod(omega, phi(c, E))
    check(w[0].hi < 0 < w[1].lo, "expected N(1) in quadrant II")
    short_angle = atan_small(w[1]/(-w[0]))
    return b, c, omega, short_angle


class End:
    def __init__(self, radius):
        self.r = r = radius.square()
        self.p = p = agm((1-r.square()).sqrt())
        self.width = PI*p/(4*agm(r))
        ratio = 4*r/(1-r).square()
        self.floor = p/(1+r)
        self.u = p/(1-r)
        self.v = self.u*ratio/2
        self.w = self.u*(3*ratio.square()/4+ratio)

    def speed(self, z):
        return self.p/norm2(sub(E, scale(self.r, prod(z, z)))).sqrt()


def centers(length, n):
    step = length/n
    turn = unit(step)
    z = unit(step/2)
    for _ in range(n):
        yield z
        z = prod(turn, z)


def lower_root_large(s):
    check(s.lo >= 2*S, "need trace at least two")
    return (s+(s.square()-4).sqrt())/2


def verify(n):
    a = ONE/4
    p1, p2 = (a, ZERO), (-a, ZERO)
    q1, q2 = (-ONE/5, ONE/10), (7*ONE/20, 3*ONE/20)
    b, c, omega, short_angle = target_normalization(q1, q2)
    source, target = End(a), End(b)
    L, H = source.width, target.width
    m = H/L
    one_point = single(p1, q1), single(p2, q2)
    print("grid", n)
    print("b, L, H", b, L, H)
    print("one-point optima", *one_point)
    print("modulus only", L/H)
    # λ = |N'|; f,g = source and target speeds in the same source angle φ.
    rad = norm2(c).sqrt()
    lam = (1+rad)/(1-rad)
    ratio = 2*rad/(1-rad).square()
    lam1 = lam*ratio
    lam2 = lam*(2*ratio.square()+ratio)
    f0, f1, f2, fmin = source.u, source.v, source.w, source.floor
    gmin = target.floor/lam
    g0 = lam*target.u
    g1 = lam1*target.u + lam.square()*target.v
    g2 = lam2*target.u+3*lam*lam1*target.v+lam.square()*lam*target.w
    # Bounds on δ',δ'',δ''' as functions of φ; the first difference
    # of positive speeds has absolute value at most their larger bound.
    d1 = Bounds(0, max(f0.hi, g0.hi))
    d2 = f1+g1
    d3 = f2+g2
    # Initial value δ(0)=π−∫_0^short_angle W_b.
    small_n = n//4
    small_step = short_angle/small_n
    short_integral = small_step * sum(target.speed(z) for z in centers(short_angle, small_n))
    delta0 = PI - short_integral + pm(short_angle*small_step.square()*target.w/24)
    check(0 < delta0.lo <= delta0.hi < PI.lo, "bad lift at angle zero")
    print("delta(0)", delta0)
    step = PERIOD/n
    # Midpoint integral prefix errors plus half-cell replacement errors.
    err_t = step.square()*(PERIOD*f2/24 + f1/8)
    err_d = step.square()*(PERIOD*d3/24 + d2/8)
    t_prefix, delta_prefix, moment = ZERO, delta0, ZERO
    modes = 8
    c_int, s_int = [ZERO]*modes, [ZERO]*modes
    offsets, derivatives = [], []
    for i, z in enumerate(centers(PERIOD, n)):
        f = source.speed(z)
        g = (1-norm2(c))*target.speed(prod(omega, phi(c, z)))/norm2(sub(z, c))
        v = g-f
        t = t_prefix + step*f/2 + pm(err_t)
        offset = delta_prefix + step*v/2 + pm(err_d)
        offsets.append(offset)
        derivatives.append(g/f)
        moment += offset*f
        base = unit(t if i < n//2 else t-PERIOD)
        power = base
        for k in range(modes):
            c_int[k] += v*power[0]
            s_int[k] += v*power[1]
            power = prod(power, base)
        t_prefix += step*f
        delta_prefix += step*v
    check((t_prefix-PERIOD).lo <= (PERIOD*step.square()*f2/24).hi and
          (t_prefix-PERIOD).hi >= -(PERIOD*step.square()*f2/24).hi, "source period")
    check((delta_prefix-delta0).lo <= (PERIOD*step.square()*d3/24).hi and
          (delta_prefix-delta0).hi >= -(PERIOD*step.square()*d3/24).hi, "lift period")
    mean = moment/n + pm(step.square()*(d2*f0+2*d1*f1+3*PI*f2)/24)
    check(0 < mean.lo and mean.hi < PI.lo, "use closest lift of the mean")
    trace = (1+m.square()+(mean/L).square())/m
    print("mean offset", mean, "mean-only lower", lower_root_large(trace))
    exp2 = exp_positive(2*L)
    exponent = ONE
    for k in range(modes):
        j = k+1
        exponent *= exp2
        tanh = (exponent-1)/(exponent+1)
        error = pm(step.square()*(d3+2*d2*j*f0+d1*(j*f1+j*j*f0.square()))/24)
        cosine = (-2*(s_int[k]/n+error))/j
        sine = (2*(c_int[k]/n+error))/j
        trace += j*(cosine.square()/tanh+sine.square()*tanh)/(2*H)
    low = lower_root_large(trace)
    check(low.lo > max(one_point[0].hi, one_point[1].hi, (L/H).hi),
          "not an improvement over the elementary lower bounds")
    print("8-mode lower expression", low)
    # Bound max T using periodic linear interpolation between cell centers.
    # T=(y+(m²+k²)/y)/m, y=g/f, k=(δ(φ)+δ(−φ))/(2L).
    def reciprocal(xmin, x1, x2):
        return (ONE/xmin, x1/xmin.square(), (2*x1.square()/xmin+x2)/xmin.square())

    rf, rf1, rf2 = reciprocal(fmin, f1, f2)
    rg, rg1, rg2 = reciprocal(gmin, g1, g2)
    y2 = g2*rf+2*g1*rf1+g0*rf2
    iy0, iy1, iy2 = f0*rg, f1*rg+f0*rg1, f2*rg+2*f1*rg1+f0*rg2
    k0, k1, k2 = 3*PI/L, d1/L, d2/L
    curvature = (y2+2*(k1.square()+k0*k2)*iy0
                 +4*k0*k1*iy1+(m.square()+k0.square())*iy2)/m
    max_t = 0
    for i, y in enumerate(derivatives):
        k = (offsets[i]+offsets[-1-i])/(2*L)
        T = (y+(m.square()+k.square())/y)/m
        max_t = max(max_t, T.hi)
    max_t += (curvature*step.square()/8).hi
    high = lower_root_large(Bounds(max_t, max_t))
    check(low.lo <= high.hi, "empty certificate")
    print("certified", decimal(low.lo), "<= K* <=", decimal(high.hi, True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid", type=int, default=16384)
    args = parser.parse_args()
    check(256 <= args.grid <= 262144 and args.grid % 4 == 0, "grid: multiple of 4 in [256,262144]")
    verify(args.grid)
