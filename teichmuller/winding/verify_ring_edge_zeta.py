"""Finite power-series checks for ring-edge-zeta.md (standard library).

Use t=A^(-3/2), replace c by 2, and discard all terms beyond every
algebraic order of the Airy expansion. Check the exact coefficients of
the resulting *model recurrence*, not the error for the infinite family.
"""
from fractions import Fraction as Q


DEGREE = 4
ZERO = (Q(0),)*(DEGREE+1)
ONE = (Q(1),)+ZERO[1:]


def require(ok, details):
    if not ok:
        raise ArithmeticError(details)


def add(*rows):
    return tuple(sum(column) for column in zip(*rows))


def scale(c, row):
    return tuple(c*v for v in row)


def times(a, b):
    return tuple(sum(a[i]*b[k-i] for i in range(k+1)) for k in range(DEGREE+1))


def shift(row, degree):
    return (Q(0),)*degree+row[:DEGREE+1-degree]


def power(row, exponent):
    # Expand a formal power by a*D(a^p)=p*(Da)*a^p.
    p = Q(exponent)
    require(row[0] == 1 or p.denominator == 1, "unsupported constant")
    out = [row[0]**p.numerator]
    for k in range(1, DEGREE+1):
        out.append(sum(((p+1)*i-k)*row[i]*out[k-i]
                       for i in range(1, k+1))/(k*row[0]))
    return tuple(out)


def airy_series():
    # g(-s)=sqrt(s)*G(s^(-3/2)), tau(-s)=s^(-1/2)*T(s^(-3/2)).
    # g^2+2dg/ds=s and d(tau)/dx=1-g*tau, x=-s.
    g, tau = [Q(1)], [Q(1)]
    for k in range(1, DEGREE+1):
        g.append(((3*k-4)*g[k-1]-sum(g[i]*g[k-i] for i in range(1, k)))/2)
        tau.append(-Q(3*k-2, 2)*tau[k-1]
                   -sum(g[i]*tau[k-i] for i in range(1, k+1)))
    # log rho = -2/(3t)+log(s)/2-log(pi)+sum 2*g[k+1]*t^k/(3k).
    # Remove -2/(3t)-log(pi) from log M=log rho+log tau.
    log_tau = [Q(0)]
    for k in range(1, DEGREE):
        log_tau.append(tau[k]-sum(i*log_tau[i]*tau[k-i]
                                  for i in range(1, k))/Q(k))
    log_mass = [Q(0)]+[log_tau[k]+2*g[k+1]/(3*k) for k in range(1, DEGREE)]
    require(g == [1, Q(-1, 2), Q(-5, 8), Q(-15, 8), Q(-1105, 128)], "field")
    require(tau[:4] == [1, 0, Q(5, 8), 0], "tau")
    require(log_mass == [0, Q(-5, 12), 0, Q(-1105, 576)], "log mass")
    return g, tau, log_mass


def rescale(row, y, leading):
    # y^leading * sum_k row[k] t^k y^(-3k/2)
    return add(*(scale(c, shift(power(y, leading-Q(3*k, 2)), k))
                 for k, c in enumerate(row) if c))


def mass_increment(log_mass, y, next_y):
    # The leading log M term has degree -1, hence the additional order.
    difference = add(power(y, Q(3, 2)), scale(-1, power(next_y, Q(3, 2))))
    leading = scale(Q(2, 3), difference[1:]+(Q(0),))
    return add(leading, rescale(log_mass, next_y, 0),
               scale(-1, rescale(log_mass, y, 0)))


def run(count):
    g, tau, log_mass = airy_series()
    slope = [Q(0)]+[Q(3*k-2, 2)*tau[k-1] for k in range(1, DEGREE+1)]
    curvature = [Q(0)]+[Q(3*k, 2)*slope[k] for k in range(DEGREE)]
    third = [Q(0)]+[Q(3*k-1, 2)*curvature[k] for k in range(DEGREE)]
    y, b, harmonic, second = ONE, ZERO, Q(0), Q(0)
    total, z3, z4, z22, z31 = ZERO, Q(0), Q(0), Q(0), Q(0)
    for j in range(1, count+1):
        # y_j=-x_j/A, b is the unnormalized reciprocal gap divided by
        # sqrt(A). Step these first, without using the predictions for P_j.
        b = add(b, rescale(g, y, Q(1, 2)))
        next_y = add(y, scale(-1, shift(power(b, -1), 1)))
        p = times(b, rescale(tau, y, Q(-1, 2)))
        u = rescale(slope, y, 0)
        amplitude = rescale(tau, y, 0)
        v = times(amplitude, rescale(curvature, y, 0))
        w = times(times(amplitude, amplitude), rescale(third, y, 0))
        require(p[:3] == (j, Q(-1, 2), -3*harmonic/8), ("P", j))
        require(u[:3] == (0, Q(1, 2), 3*harmonic/4), ("tau derivative", j))
        require(v[:3] == (0, 0, Q(3, 4)), ("tau curvature", j))
        require(w[:4] == (0, 0, 0, Q(15, 8)), ("third derivative", j))
        W = add(p, scale(Q(1, 2), u))
        difference = add(times(u, u), scale(-2, v))
        require(W[:4] == (j, Q(-1, 4), 0, -Q(35, 32)-5*second/32), ("W", j))
        require(difference[:4] == (0, 0, Q(-5, 4), -15*harmonic/4), ("u^2-2v", j))
        # Evaluate the local integral both by integrating the reciprocal
        # Taylor series and by subtracting the two logarithms of the mass.
        taylor = add(power(p, -1), scale(Q(-1, 2), times(u, power(p, -2))),
                     times(add(scale(Q(1, 3), times(u, u)), scale(Q(-1, 6), v)),
                           power(p, -3)))
        inc = mass_increment(log_mass, y, next_y)
        expected = (Q(1, j), Q(1, 4*j*j), Q(-1, 24*j**3))
        require(inc[:3] == taylor[:3] == expected, ("increment", j))
        centered = add(power(W, -1), scale(Q(1, 12), times(difference, power(W, -3))),
                       scale(Q(-1, 24), times(w, power(W, -4))))
        require(inc[:4] == centered[:4], ("centered expansion", j))
        cubic = ((35+5*second)/(32*j*j)-5*harmonic/(16*j**3)-Q(9, 64*j**4))
        require(inc[3] == cubic, ("cubic", j, inc[3], cubic))
        require(all(isinstance(c, Q) for c in inc), "unexpected inexact arithmetic")
        total = add(total, inc)
        z22 += second/(j*j)
        z31 += harmonic/(j**3)
        harmonic += Q(1, j)
        second += Q(1, j*j)
        z3 += Q(1, j**3)
        z4 += Q(1, j**4)
        y = next_y
    require(total[:3] == (harmonic, second/4, -z3/24), "summed coefficients")
    require(total[1]+log_mass[1] == (6*second-10)/24 and log_mass[2] == 0,
            "matching signs")
    require(2*z22 == second**2-z4, "finite double sum")
    # Sum 1/(i^2 j^2) on i+j<=count by the identity
    # (1/i^2+1/j^2)/(i+j)^2 + 2(1/i+1/j)/(i+j)^3 = 1/(i^2 j^2).
    triangle = sum(Q(1, i*i*j*j) for i in range(1, count)
                   for j in range(1, count+1-i))
    require(triangle == 2*z22+4*z31, "triangular decomposition")
    require(total[3] == 35*second/32+5*z22/32-5*z31/16-9*z4/64,
            "summed cubic")
    # The following tests the combination, not the infinite identities
    # zeta(2,2)=3*zeta(4)/4 and zeta(3,1)=zeta(4)/4 themselves.
    require(Q(5, 32)*Q(3, 4)-Q(5, 16)*Q(1, 4)-Q(9, 64) == -Q(13, 128),
            "zeta(4) coefficient")
    print(f"PASS: {count} formal sparse steps; direct log-mass and Taylor checks.")
    print("Finite matched coefficients (t, t^2, t^3):",
          *(float(total[k]+log_mass[k]) for k in range(1, 4)))
    print("Model recurrence only; does not bound the infinite-edge error.")


if __name__ == "__main__":
    run(64)
