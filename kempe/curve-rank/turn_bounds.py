"""Rational certificates for the frozen theta=pi/2 bridge in turn.md.

Run from repository root: python -B kempe/curve-rank/turn_bounds.py
No external packages. This bounds the length of a particular rank-three
path; it does not assume or certify that the path is a shortest geodesic.
"""
from fractions import Fraction as Q
from itertools import permutations


A = Q(3, 4)
LEFT, RIGHT = Q("1.368"), Q("1.377")
BEGIN_LOW, BEGIN_HIGH = Q("1.36831"), Q("1.36832")
SLOPE_LOW, SLOPE_HIGH = Q(".00838"), Q(".0085")


def equation(k, b):
    """The polynomial det(H)/(1-u^2)^2, with k=1-u^2."""
    a = A
    return (256 - 64*(a+b) - a*a - 42*a*b - 41*b*b
            + k*(a**3/4 - 9*b**3/4 + 8*a*b + 5*a*a*b/4 - 5*a*b*b/4)
            + k*k*a*a*b*b/16)


def derivatives(k, b):
    """Partial derivatives F_k and F_b."""
    a = A
    fk = a**3/4 - 9*b**3/4 + 8*a*b + 5*a*a*b/4 - 5*a*b*b/4 + k*a*a*b*b/8
    fb = -64-42*a-82*b + k*(8*a+5*a*a/4-5*a*b/2-27*b*b/4) + k*k*a*a*b/8
    return fk, fb


def endpoint(sign):
    p, q = [-4*sign, 5, 0, 1], [-5, 4*sign, -1, 0]
    return [[p[i]*p[j]-q[i]*q[j] for j in range(4)] for i in range(4)]


def bridge(u, b):
    k = 1-u*u
    plus, minus = endpoint(1), endpoint(-1)
    h = [[((1+u)*x+(1-u)*y)/2 for x, y in zip(row1, row2)]
         for row1, row2 in zip(plus, minus)]
    h[1][1] -= k*A
    h[0][2] += k*A/2
    h[2][0] += k*A/2
    h[2][2] -= k*b
    h[1][3] += k*b/2
    h[3][1] += k*b/2
    return h


def determinant(h):
    value = Q(0)
    for order in permutations(range(4)):
        term = (-1)**sum(order[j] > order[i] for i in range(4) for j in range(i))
        for i, j in enumerate(order):
            term *= h[i][j]
        value += term
    return value


def check_pencil():
    # Polynomial identity tests, not samples along the implicit root.
    # Entries have bidegree <= (2,1) in (u,b); both determinant formulae
    # have bidegree <= (8,4). Nine times five distinct nodes suffice.
    for i in range(-4, 5):
        for j in range(5):
            u, b = Q(i, 4), Q(j)
            k, delta = 1-u*u, 9+16*u*u
            h = bridge(u, b)
            coeffs = [Q(0)]*7
            for x, row in enumerate(h):
                for y, entry in enumerate(row):
                    assert entry == h[y][x]
                    coeffs[x+y] += entry
            # (t^2-1)(t^2+9)(t^2+1)
            assert coeffs == [-9, 0, -1, 0, 9, 0, 1]
            if abs(u) == 1:
                assert h == endpoint(int(u))
            assert determinant(h) == k*k*equation(k, b)
            assert h[3][3] == 1
            m = [[h[x][y]-h[x][3]*h[3][y] for y in range(3)] for x in range(3)]
            assert m[0][0] == -delta
            # Multiply the Schur complement by delta to avoid division.
            s = [[delta*m[x][y]+m[x][0]*m[0][y] for y in (1, 2)] for x in (1, 2)]
            p = 144 + delta*A + 45*b + 9*k*b*b/4
            q = 16 - 5*A - delta*b + k*A*A/4
            r = 64 + 10*(b-A) - k*A*b
            assert s == [[-k*p, -k*u*r], [-k*u*r, k*q]]
            assert p*q + (1-k)*r*r == delta*equation(k, b)
    print("45 rational interpolation nodes: target, determinant, pivots and residual block.")


def check_branch():
    """Rectangular bounds and comparison along the unique root b(k)."""
    a, l, r = A, LEFT, RIGHT
    # F_bb <= -82 and F_kb < -8.3 on [0,1] x [l,r].
    assert -5*a/2-27*l/2+a*a/8 < 0
    assert 8*a+5*a*a/4-5*a*l/2-27*l*l/4+a*a*r/4 < -Q("8.3")
    assert a*a*r*r/8 < Q(".134")  # F_kk
    # Consequently F_b decreases in both inputs, F_k increases in k only.
    assert -218 < derivatives(1, r)[1] < derivatives(0, l)[1] < -207
    assert derivatives(0, r)[0] > Q("1.68")
    assert equation(0, l) > 0 > equation(1, r)
    assert equation(0, BEGIN_LOW) > 0 > equation(0, BEGIN_HIGH)
    # b' > coarse. Along b(k) the function D=F_k+c F_b decreases:
    # D'=F_kk+(b'+c)F_kb+c b' F_bb.
    coarse = Q("1.68")/218
    assert Q(".134")-Q("8.3")*(coarse+SLOPE_LOW)-82*coarse*SLOPE_LOW < 0
    fk, fb = derivatives(0, l)
    assert fk+SLOPE_HIGH*fb < 0  # D(0,b(0)) <= D(0,l).
    b1 = (16-5*a+a*a/4)/9
    assert l < b1 < r and equation(1, b1) == 0
    fk, fb = derivatives(1, b1)
    assert fk+SLOPE_LOW*fb > 0
    print("Unique branch from 1.36831 < b(0) < 1.36832 to b(1) =", b1)
    print("Implicit derivative: 0.00838 < b'(k) < 0.0085.")


def multiply(a, b):
    result = [Q(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i+j] += x*y
    return result


def length_bound(b0, slope, degree):
    # With w=u^2, x=3w/32*(A^2+(b0+2*slope*(1-w))^2).
    # The length is 16 times the integral on 0<=u<=1 of sqrt(1+x)
    # when the bounding affine expression replaces b+k*b'.
    linear = [b0+2*slope, -2*slope]
    quadratic = multiply(linear, linear)
    quadratic[0] += A*A
    x = [Q(0)]+[3*y/32 for y in quadratic]
    total, factor, power = Q(1), Q(1), [Q(1)]
    for i in range(1, degree+1):
        power = multiply(power, x)
        factor *= Q(3-2*i, 2*i)
        total += factor*sum(y/(2*j+1) for j, y in enumerate(power))
    return 16*total


def check_length():
    # On [0,1], u*(b0+2*slope*(1-u^2)) increases. For sqrt(1+x)
    # on x>=0 Taylor truncations at even/odd degree bound below/above.
    assert BEGIN_HIGH > 4*SLOPE_HIGH
    speed2 = 64+6*(A*A+BEGIN_HIGH**2)
    assert speed2 < Q("8.867")**2
    lo = length_bound(BEGIN_LOW, SLOPE_LOW, 6)
    hi = length_bound(BEGIN_HIGH, SLOPE_HIGH, 5)
    assert Q("16.593779") < lo < hi < Q("16.593853")
    print("Frobenius speed in u < 8.867; bridge length in (16.593779, 16.593853).")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to keep the certificate checks.")
    check_pencil()
    check_branch()
    check_length()
