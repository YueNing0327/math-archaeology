"""Exact checks for the global lower barrier in turn.md (standard library).

Run from repository root: python -B kempe/curve-rank/turn_floor.py
The polynomial identities and rectangle inequalities below are symbolic;
none are inferred from sampling angles or points of a path.
"""
from fractions import Fraction as Q
from math import comb, lcm


class Polynomial(dict):
    """Sparse rational polynomials in u, v=(10c+1)/2, t, Z and s."""
    def __init__(self, terms):
        super().__init__((key, value) for key, value in terms.items() if value)

    @staticmethod
    def cast(value):
        if isinstance(value, Polynomial):
            return value
        return Polynomial({(0, 0, 0, 0, 0): Q(value)})

    def __add__(self, other):
        terms = self.copy()
        for key, value in self.cast(other).items():
            terms[key] = terms.get(key, 0) + value
        return Polynomial(terms)

    __radd__ = __add__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        terms = {}
        other = self.cast(other)
        for a, value in self.items():
            for b, scale in other.items():
                key = tuple(i+j for i, j in zip(a, b))
                terms[key] = terms.get(key, 0) + value*scale
        return Polynomial(terms)

    __rmul__ = __mul__

    def __truediv__(self, other):
        return self * (Q(1)/other)

    def __pow__(self, power):
        assert isinstance(power, int) and power >= 0
        result = self.cast(1)
        for _ in range(power):
            result *= self
        return result

    def coefficient(self, t_power, z_power, s_power=0):
        return Polynomial({(i, j, 0, 0, 0): value
                           for (i, j, a, b, e), value in self.items()
                           if (a, b, e) == (t_power, z_power, s_power)})


u, v, t, Z, s = (Polynomial({tuple(int(i == j) for i in range(5)): Q(1)})
                 for j in range(5))
c = (2*v-1)/10
S = 1-c*c
k = 1-u*u
d = 25-16*k*S
alpha, beta = Q(".75"), Q("1.375")
b = -u*(Q(".346")-Q(".074")*u**2+Q(".0056")*u**4)
g0 = (Q("2.4428")+Q(".052")*u**2-Q(".091")*u**4+Q(".023")*u**6)*k-Q(".00005")
g = g0-(Q("2.28")-Q(".8")*u**2)*u*k*c-20*c**2
x = 20*c*u+(t-g-beta*Z)/alpha
z = -4*c*u+Z


def reduce_s(poly):
    """Use sin^2(theta)=S; the expressions passed here are even in s."""
    assert all(e % 2 == 0 for *_, e in poly)
    result = Polynomial.cast(0)
    for power in {e for *_, e in poly}:
        terms = Polynomial({(i, j, a, h, 0): value
                            for (i, j, a, h, e), value in poly.items() if e == power})
        result += terms*S**(power//2)
    return result


def check_schur():
    # Build H_m from the two original P^2-Q^2 pairs of fiber.md, section 7.
    h = [[Polynomial.cast(0) for _ in range(4)] for _ in range(4)]
    for sign in (-1, 1):
        p = [-4*sign*s, 5+2*sign*c, 0, 1]
        q = [-5, 4*sign*s, -1-2*sign*c, 0]
        for i in range(4):
            for j in range(4):
                h[i][j] += Q(1, 2)*(p[i]*p[j]-q[i]*q[j])
    h[1][1] += x
    h[0][2] = h[2][0] = h[0][2]-x/2
    h[1][2] = h[2][1] = h[1][2]+4*u*s
    h[0][3] = h[3][0] = h[0][3]-4*u*s
    h[2][2] += z
    h[1][3] = h[3][1] = h[1][3]-z/2
    assert h[3][3] == Polynomial.cast(1)
    m = [[h[i][j]-h[i][3]*h[3][j] for j in range(3)] for i in range(3)]
    assert reduce_s(m[0][0]) == -d
    # d*s^2 times the Schur form on (b/s,1) equals d times it on (b,s).
    residual = d*(b*b*m[1][1]+2*b*s*m[1][2]+s*s*m[2][2])+(b*m[0][1]+s*m[0][2])**2
    w = -8*c+4*u*(5-z/2)
    G = d*((9+20*c*c+x-(5-z/2)**2)*b*b+2*S*(8*c+4*u)*b+S*(-1-4*c*c+z))
    G += S*(5+x/2-b*w)**2
    assert reduce_s(residual) == G
    assert all(a+h <= 2 and e == 0 for _, _, a, h, e in G)
    assert G.coefficient(2, 0) == 4*S/9
    print("Schur identity verified; G is quadratic in (t,Z) with [t^2]G = 4S/9.")
    return G


def bernstein(poly):
    """Tensor Bernstein coefficients on [0,1]^2, scaled to integers."""
    assert all(a == h == e == 0 for _, _, a, h, e in poly)
    n = max(i for i, *_ in poly)
    m = max(j for _, j, *_ in poly)
    # x^k has degree-n Bernstein coefficients C(i,k)/C(n,k).
    table = [[poly.get((i, j, 0, 0, 0), Q(0))/comb(n, i)/comb(m, j)
              for j in range(m+1)] for i in range(n+1)]
    scale = lcm(*(value.denominator for row in table for value in row))
    table = [[int(value*scale) for value in row] for row in table]
    table = [[sum(comb(i, a)*table[a][j] for a in range(i+1))
              for j in range(m+1)] for i in range(n+1)]
    return [[sum(comb(j, h)*row[h] for h in range(j+1))
             for j in range(m+1)] for row in table]


def split(row):
    """Two de Casteljau halves with common denominator increased by 2^n."""
    left, right = [], []
    while row:
        left.append(row[0] << (len(row)-1))
        right.append(row[-1] << (len(row)-1))
        row = [x+y for x, y in zip(row, row[1:])]
    return left, right[::-1]


def positive(table, depth=0):
    # Subdivide along alternating axes only where the convex hull test fails.
    if min(map(min, table)) > 0:
        return 1, depth
    assert depth < 30 and all(table[i][j] > 0 for i in (0, -1) for j in (0, -1))
    halves = zip(*(split(row) for row in table))
    children = [positive(list(zip(*part)), depth+1) for part in halves]
    return sum(n for n, _ in children), max(h for _, h in children)


def check_barrier(G):
    A, B, C = [G.coefficient(0, h) for h in (2, 1, 0)]
    D, E = G.coefficient(1, 0), G.coefficient(1, 1)
    for name, poly, bound in [
            ("A", A, Q(".83")),
            ("4AC-B^2", 4*A*C-B*B, Q(".003")),
            ("G_t(0,-2)", D-2*E, 2),
            ("G_t(0,+2)", D+2*E, 2)]:
        table = bernstein(poly-bound)
        leaves, depth = positive(table)
        print(f"{name} > {bound}: bidegree ({len(table)-1},{len(table[0])-1}), "
              f"{leaves} boxes, maximum depth {depth}.")


def integral(poly):
    assert all(j == a == h == e == 0 for _, j, a, h, e in poly)
    return sum(value/(i+1) for (i, *_), value in poly.items())


def check_integral():
    lam = Q(".375")*u*(1-Q(".115")*u**2+Q(".016")*u**4)
    derivative = Polynomial({(i-1, 0, 0, 0, 0): i*value
                             for (i, *_), value in lam.items() if i})
    positive(bernstein(derivative))
    q = Q(2, 3)*(alpha**2+beta**2)*lam**2
    limit = Q(".19")
    assert sum(q.values()) < limit  # q increasing, maximum at u=1.
    # sqrt(1-q) = 1 - sum a_j q^j; positive a_j decrease, hence
    # the discarded tail is at most a_{N+1} * limit^(N+1)/(1-limit).
    degree = 9
    upper = 16+2*integral(derivative*g0)
    coefficient, power = Q(1, 2), Polynomial.cast(1)
    for j in range(1, degree+1):
        power *= q
        upper -= 16*coefficient*integral(power)
        coefficient *= Q(2*j-1, 2*j+2)
    lower = upper-16*coefficient*limit**(degree+1)/(1-limit)
    assert Q("16.59052893") < lower < upper < Q("16.59052895")
    print("Calibration integral in (16.59052893, 16.59052895).")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to keep the certificate checks.")
    check_barrier(check_schur())
    check_integral()
