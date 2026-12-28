"""Rational checks for the linear response kernel; also works with -O.

Let F,G solve f''=xf with data (1,0),(0,1), u=-Ai'(0)/Ai(0).
Since Bi(0)=sqrt(3) Ai(0), Bi'(0)=-sqrt(3) Ai'(0), the Wronskian
gives 2*pi*sqrt(3)*u*Ai(0)^2=1. Therefore
   K_c(r)=c^(-1/3) G(x)(F(x)-u G(x)), x=r/c^(2/3).
Thus K_c''(0)=-2u/c^(5/3). Put R=K_c-1/(2 sqrt(r)).
For m=0,1,2 integrate c^2 K'''=4rK'+2K by parts:
 (4m+2) int_0^b r^m R dr = 4 b^(m+1) R(b) - c^2 [P_m(b)-P_m(0)],
 P_0=K'', P_1=r K''-K', P_2=r^2 K''-2r K'+2K.
With the differentiated Airy asymptotics, the terms at infinity vanish,
giving moments (-u c^(1/3), -c/6, 0).

Checks: formal series coefficients, integration by parts, angular signs
and exact rational enclosures of FINITE integrals. This does not prove
Airy asymptotics, a contour rotation or any infinite particle limit.
"""
from fractions import Fraction as Q
from math import isqrt


def require(ok, details):
    if not ok:
        raise ArithmeticError(details)


def basis(first, n):
    row = [Q(0)]*(n+1)
    row[first] = Q(1)
    for j in range(n-2):
        row[j+3] = row[j]/((j+2)*(j+3))
    return row


def coefficients():
    degree = 60
    f, g = basis(0, degree), basis(1, degree)
    # Keep the two coefficients of 1 and -u separate throughout.
    for j0, basis_row in [(1, f), (2, g)]:
        row = [sum(g[j]*basis_row[k-j] for j in range(k+1))
               for k in range(degree+1)]
        require(row[:3] == [int(i == j0) for i in range(3)], "initial data")
        for k in range(degree-2):
            require((k+1)*(k+2)*(k+3)*row[k+3] == (4*k+2)*row[k],
                    ("third-order equation", k, j0))
    # Check P_m(b)-P_m(0) against the integral of r^m K''' for K=r^j.
    b = Q(3, 2)
    for m in range(3):
        for j in range(degree+1):
            coeff = j*(j-1)-m*j+m*(m-1)
            power = m+j-2
            boundary = coeff*(b**power-int(power == 0))
            integral = j*(j-1)*(j-2)*b**power/power if j >= 3 else Q(0)
            require(boundary == integral, ("boundary", j, m))


def angular():
    # Encode a+b*omega using omega^2=omega-1. The coefficient b
    # multiplies sqrt(3)/2 in the imaginary part. Include the binomial
    # factors from (1+omega*r/A)^(-2).
    a, b = 1, 0
    factors = []
    for k in range(1, 5):
        a, b = -b, a+b
        if k >= 2:
            factors.append((-1)**(k-2)*(k-1)*b)
    require(factors == [1, 0, -3], "angular signs")
    for root in (Q(1, 2), Q(1), Q(3)):
        # c=root^3. Test the coefficient of u in the zeroth moment.
        c = root**3
        data = [-2/root**5, -1/c, 0]
        moments = [c*c*v/(4*m+2) for m, v in enumerate(data)]
        require(moments == [-root, -c/6, 0], "moment scalings")
        require([a*b for a, b in zip(moments, factors)] == [-root, 0, 0],
                "only constant moment contributes")


STOP = 540


def basis_interval(first, x, derivative):
    """Positive series bounds for either of the two initial-value solutions."""
    term = Q(x**first)
    total = Q(0)
    for n in range(first, STOP, 3):
        total += term*n/x if derivative else term
        term *= Q(x**3, (n+2)*(n+3))
    # Beyond STOP differentiation adds a factor <2 to successive ratios.
    require(4*x**3 < STOP**2, "basis tail")
    return total, total+2*(term*(n+3)/x if derivative else term)


def slope_interval():
    # Ai(25)>0 and Ai'(25)<0 imply F'/G'<u<F/G.
    f, g = (basis_interval(i, 25, False) for i in range(2))
    df, dg = (basis_interval(i, 25, True) for i in range(2))
    lo, hi = df[0]/dg[1], f[1]/g[0]
    require(0 < lo < hi < 1 and hi-lo < Q(1, 10**65), "slope enclosure")
    return lo, hi


def integral_component(first, m, b):
    # Integrate r^m times the third-order series with leading term r^first.
    term = Q(b**(m+first+1), m+first+1)
    total = Q(0)
    for n in range(first, STOP, 3):
        total += term
        term *= Q((4*n+2)*b**3*(n+m+1), (n+1)*(n+2)*(n+3)*(n+m+4))
    require(10*b**3 < STOP**2, "integral tail")
    return total, total+2*term


def finite_integrals():
    u, v = slope_interval()
    targets = [(-v, -u), (Q(-1, 6), Q(-1, 6)), (Q(0), Q(0))]
    print("c=1, moments of R up to b (rounded for display):")
    for b in (4, 9, 16):
        row = []
        for m, (lower, upper) in enumerate(targets):
            p, q = (integral_component(i, m, b) for i in (1, 2))
            base = Q(b**m*isqrt(b), 2*m+1)
            lo, hi = p[0]-v*q[1]-base, p[1]-u*q[0]-base
            require(0 < hi-lo < Q(1, 10**20), "finite integral width")
            # R_1(r) starts with 5/(64 r^(7/2)). This tests, but does
            # not assume in obtaining lo and hi, the expected tail size.
            tail = Q(5, 32*(5-2*m)*isqrt(b)**(5-2*m))
            require(Q(9, 10)*tail < lower-hi <= upper-lo < Q(11, 10)*tail,
                    ("leading tail", m, b, float((lower-hi)/tail)))
            row.append(float((lo+hi)/2))
        print(f"b={b:2d}", " ".join(f"{x:.12f}" for x in row))
    print("Expected limits:", float(-u), -1/6, 0)


if __name__ == "__main__":
    coefficients()
    angular()
    finite_integrals()
    print("PASS: series, endpoint signs, angular factors, 9 finite integrals.")
