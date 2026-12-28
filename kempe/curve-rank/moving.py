"""Exact finite-speed certificate and point evaluator for moving.md.

python -B kempe/curve-rank/moving.py
python -B kempe/curve-rank/moving.py --speed 1000 --theta 1.57
python -B kempe/curve-rank/moving.py --speed 100 --u 0.5

Only the point evaluator uses floating point. No third-party packages.
"""
import argparse
from fractions import Fraction as Q
from math import asin, comb, cos, isfinite, pi, prod, sin, sqrt


def clock(w, e):
    """cos(theta) = e*u*p(u^2, e), e = 1/speed."""
    a = 8 + 65*e + 1800*e**2
    b = Q(".31015") + 24*e + 4400*e**2
    c = -Q(".01410") - 4*e + 2000*e**2
    return a + w*(b + w*(c + Q(".00090")*w))


def schur(u, c, b):
    """Scaled residual block k/delta * [[-P, -s R], [-s R, J]]."""
    w, k = u*u, 1-u*u
    delta = 25-16*k*(1-c*c)
    p = (144 + Q(".75")*(9+16*w) + 45*b + Q("2.25")*k*b*b
         + (320+50*b)*u*c + c*c*(12*(1+k)+80*b+4*k*b*b)
         - 320*u*c**3 - 256*c**4)
    j = Q("12.25") + 9*k/64 - delta*b + Q("56.5")*u*c - 52*c*c - 64*(u+c)*c**3
    r = (Q("56.5") + (10-Q(".75")*k)*b)*u - 109*c + w*c*(20*b-3) - 144*u*c*c - 128*c**3
    return delta, p, j, r


def equation(u, c, b):
    _, p, j, r = schur(u, c, b)
    return p*j + (1-c*c)*r*r


def gram(u, c, s, b):
    k = 1-u*u
    x, z = 20*c*u-Q(".75")*k, -4*c*u-b*k
    return [[-9-16*c*c, -8*s*c, -5-x/2, -4*u*s],
            [-8*s*c, 9+20*c*c+x, 8*s*c+4*u*s, 5-z/2],
            [-5-x/2, 8*s*c+4*u*s, -1-4*c*c+z, 0],
            [-4*u*s, 5-z/2, 0, 1]]


# Numerical interface, separate from the proof.
def decreasing_zero(function, lo, hi):
    for _ in range(60):
        mid = (lo+hi)/2
        value = function(mid)
        if value == 0:
            return mid
        if value > 0:
            lo = mid
        else:
            hi = mid
    return (lo+hi)/2


def point(speed, *, theta=None, u=None):
    """Return approximate (theta, u, b or None on rank two, H)."""
    if not isfinite(speed) or speed < 100 or (theta is None) == (u is None):
        raise ValueError("Use finite speed >= 100 and exactly one of theta or u.")
    e = 1/speed
    if theta is None:
        if not -1 <= u <= 1:
            raise ValueError("The window parameter u must be in [-1, 1].")
        c = e*u*clock(u*u, e)
        theta, s = pi/2-asin(c), sqrt(1-c*c)
    else:
        if not 0 <= theta <= pi:
            raise ValueError("theta must be in [0, pi].")
        c, s = (0., 1.) if theta == pi/2 else (cos(theta), sin(theta))
        if theta == pi:
            s = 0.
        if abs(c) >= e*clock(1, e):
            u = 1. if c > 0 else -1.
        else:
            u = decreasing_zero(lambda t: c-e*t*clock(t*t, e), -1., 1.)
    b = None if abs(u) == 1 else decreasing_zero(lambda t: equation(u, c, t), 1.19, 1.55)
    return theta, u, b, gram(u, c, s, b or 0.)


# Sparse three-variable polynomials over Q. No numerical coefficient fitting.
class Polynomial(dict):
    def __init__(self, value):
        if not isinstance(value, dict):
            value = {(0, 0, 0): Q(value)}
        super().__init__((key, q) for key, q in value.items() if q)

    def __add__(self, other):
        terms = self.copy()
        for key, q in Polynomial(other).items():
            terms[key] = terms.get(key, 0)+q
        return Polynomial(terms)

    __radd__ = __add__

    def __mul__(self, other):
        terms = {}
        other = other if isinstance(other, Polynomial) else Polynomial(other)
        for (i, j, k), q in self.items():
            for (a, b, c), r in other.items():
                key = (i+a, j+b, k+c)
                terms[key] = terms.get(key, 0) + q*r
        return Polynomial(terms)

    __rmul__ = __mul__

    def __truediv__(self, other):
        return self*Q(1, other)

    def __neg__(self):
        return self*(-1)

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return (-self)+other

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        power = Polynomial(1)
        for _ in range(n):
            power *= self
        return power

    def partial(self, axis):
        return Polynomial({key[:axis]+(key[axis]-1,)+key[axis+1:]: q*key[axis]
                           for key, q in self.items() if key[axis]})

    def substitute(self, x, y, z):
        powers = []
        for axis, value in enumerate((x, y, z)):
            row = [Polynomial(1)]
            for _ in range(max(key[axis] for key in self)):
                row.append(row[-1]*value)
            powers.append(row)
        a, b, c = powers
        return sum((q*a[i]*b[j]*c[k] for (i, j, k), q in self.items()), Polynomial(0))


def variables():
    return (Polynomial({key: Q(1)}) for key in ((1, 0, 0), (0, 1, 0), (0, 0, 1)))


def certify(label, polynomial, floor=0, *, strict=True):
    """Exact tensor Bernstein coefficients on the unit cube."""
    degree = tuple(max(key[axis] for key in polynomial) for axis in range(3))
    table = polynomial
    for axis, n in enumerate(degree):
        new = {}
        for key, value in table.items():
            j = key[axis]
            scale = value/comb(n, j)
            for i in range(j, n+1):
                target = key[:axis]+(i,)+key[axis+1:]
                new[target] = new.get(target, 0) + scale*comb(i, j)
        table = new
    assert all(isinstance(q, Q) for q in table.values())
    minimum = min(table.values())
    if len(table) < prod(n+1 for n in degree):  # omitted zero coefficients
        minimum = min(0, minimum)
    assert (minimum > floor if strict else minimum >= floor), (label, minimum)
    print(f"{label:21} degree {str(degree):13} {'>' if strict else '>='} {floor}")


def check_strip():
    u, c, b = variables()
    k, s2 = 1-u*u, 1-c*c
    delta, p, j, r = schur(u, c, b)
    # Eliminate index 3. Odd factors of s are kept outside l and m.
    h = gram(u, c, Polynomial(1), b)
    # Target (t^2-1)((t^2+5)^2-(2ct-4s)^2); odd coefficients divided by s.
    coefficients = [sum(h[i][j] for i in range(4) for j in range(4) if i+j == n)
                    for n in range(7)]
    assert coefficients == [-9-16*c*c, -16*c, -1+20*c*c, 16*c, 9-4*c*c, 0, 1]
    assert h[3][3] == 1 and h[2][3] == 0
    assert h[0][0]-s2*h[0][3]**2 == -delta
    l = h[0][1]-h[0][3]*h[1][3]
    m = h[1][2]
    # Eliminate index 0. Compare all three entries without division.
    assert delta*(h[1][1]-h[1][3]**2)+s2*l*l == -k*p
    assert delta*h[2][2]+h[0][2]**2 == k*j
    assert delta*m+l*h[0][2] == -k*r
    g = equation(u, c, b)
    x, y, t = 2*u-1, (2*c-1)/10, Q("1.19")+Q(".36")*b
    certify("P on strip", p.substitute(x, y, t), 179)
    certify("-G_b on strip", -g.partial(2).substitute(x, y, t), 1100)
    certify("G at b=1.19", g.substitute(x, y, Q("1.19")), 159)
    certify("-G at b=1.55", -g.substitute(x, y, Q("1.55")), 194)
    return g


def determinant(g):
    """Change c to u*v; divide exactly by delta to obtain det(H)/k^2."""
    w, v, b = variables()
    assert all((i+j) % 2 == 0 for i, j, _ in g)
    # The map (i,j) -> ((i+j)/2,j) is injective.
    reduced = Polynomial({((i+j)//2, j, k): q for (i, j, k), q in g.items()})
    delta = 25-16*(1-w)*(1-w*v*v)
    f = Polynomial(0)
    for power in range(3):  # delta has constant term 9 in w
        residue = reduced-delta*f
        f += Polynomial({key: q/9 for key, q in residue.items() if key[0] == power})
    assert delta*f == reduced
    return f


def check_clock(f):
    w, y, t = variables()
    e = y/100
    k = 1-w
    p = clock(w, e)
    h = p + 2*w*p.partial(0)
    v, d = e*p, e*h
    certify("p_w", p.partial(0))
    certify("0.1-v", Q(".1")-v)
    certify("0.14-d", Q(".14")-d)
    assert clock(Q(1), e) == Q("8.29695")+85*e+8200*e**2
    for speed, bound in [(100, Q(20)), (1000, Q("16.781"))]:
        limit = Q(1, speed)
        assert clock(Q(1), limit) < bound/2-(bound/2)**3*limit**2/6
    # Derivatives after substitution include the w-dependence of v.
    f = f.substitute(w, v, t)
    fw, fb = f.partial(0), f.partial(2)
    lo = Q("1.37673") - w*(Q(".0085")+(14+300*e)*e)
    hi = Q("1.37674") - w*(Q(".00837")+11*e)
    slope = Q(".00839") + Q(".00009")*w + (12+2*w+360*e)*e
    certify("L-1.19", lo-Q("1.19"))
    certify("U-L", hi-lo)
    certify("1.38-U", Q("1.38")-hi)
    certify("F at L", f.substitute(w, y, lo), Q(".0013"))
    certify("-F at U", -f.substitute(w, y, hi), Q(".0008"))
    band = lo+(hi-lo)*t
    certify("F_w-B F_b", (fw-slope*fb).substitute(w, y, band), Q(".0013"))
    certify("-F_w", -fw.substitute(w, y, band), Q("1.75"))
    # In the exact speed formula replace Z by its upper bound.
    s2 = 1-w*v*v
    x = Q(".75")+10*(v+d)
    z = hi+k*slope-2*(v+d)
    a = 4*(s2-w*v*d)
    r = 8*(1-2*w*v*v)*d
    certify("lower Z-4vd", lo-2*(v+d)-4*v*d, Q(".69"))
    m = (4*w*s2*((16*v*d)**2+(20*v*d+x)**2+(z-4*v*d)**2+(x*x+z*z)/2)
         + 4*(r*r+r*a+a*a))
    certify("h^2-M-16e-.0006w", h*h-m-16*e-Q(".0006")*w, strict=False)
    print("Width < 20/V for V >= 100; < 16.781/V for V >= 1000.")


def check_lower_and_table():
    # The two 2x2 blocks at the centered chord midpoint have both
    # singular values larger than a for every 0 <= r <= 1/10.
    y, _, _ = variables()
    r = y/10
    a = Q("1.4")-Q("2.5")*r
    certify("even shifted block",
            (5+10*r)**2-(9+16*r*r+a)*(1+4*r+4*r*r+a))
    certify("odd shifted block",
            (5+2*r)**2-(9+20*r+20*r*r+a)*(1+a))
    assert Q(".99")*(2496-256*(1+Q(".6")+Q(".16"))) > 2000
    assert 8**2 + Q(".4")**2 + 8**2 < Q("11.5")**2
    assert Q("11.5")+21*Q(".1") < 14
    assert Q(4*2000, 2000+4*14**2) == Q(250, 87)
    for speed, lower, upper in [(100, "17.623", "19.968"), (200, "16.843", "17.860"),
                                (500, "16.429", "17.001"), (1000, "16.300", "16.781"),
                                (10000, "16.187", "16.612")]:
        h = Q(lower)/(2*speed)
        s = h-h**3/6
        assert 0 < h < Q(".1")
        assert (Q(lower)**2 < 256*(1-h*h/2)**2*(1+2*s+4*s*s)
                + Q(250, 87)*(Q("1.4")-Q("2.5")*h)**2)
        h = Q(upper)/(2*speed)
        assert 0 < h < Q(".1")
        assert speed*(h-h**3/6) > clock(Q(1), Q(1, speed))
        print(f"V={speed:5}: {lower} < V*tau(V) < {upper}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--speed", type=float, default=1000)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--theta", type=float)
    group.add_argument("--u", type=float)
    args = parser.parse_args()
    if args.theta is not None or args.u is not None:
        theta, u, b, h = point(args.speed, theta=args.theta, u=args.u)
        print("Floating approximation: theta =", theta, "u =", u, "b =", b)
        for row in h:
            print(" ".join(f"{float(x):18.12g}" for x in row))
        return
    if not __debug__:
        raise RuntimeError("Run without -O to keep certificate checks.")
    check_clock(determinant(check_strip()))
    check_lower_and_table()


if __name__ == "__main__":
    main()
