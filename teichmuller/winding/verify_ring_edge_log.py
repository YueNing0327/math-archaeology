"""Independent vertical and rotated Airy integrals; Python standard library.

Run: python -B verify_ring_edge_log.py (and optionally with -O).
This is a floating-point check, not interval quadrature or a proof of the
reduction from the particles to the Airy integral. See the identities below.

Let w=exp(i*pi/3), a=1/w, u(s)=-Ai'(s)/Ai(s), h(s)=u(s)-sqrt(s).
Then F_c(z)=c^(1/3)*a*u(a*z/c^(2/3)). For X,c>0 put
  I= Re int_0^infty -F_c'(it)/(X+it)^2 dt / pi.
Rotate z=it to w*r, without crossing any poles. With t=c^(2/3)*s/X,
  pi*X^2*I = c^(1/3) int u'(s) sqrt(3)/2 (1+2t)/(1+t+t^2)^2 ds.
The kernel is -Im[a/(1+w*t)^2], in particular the sign is positive.
Alternatively remove -i sqrt(z) from F_c before integrating by parts:
  X^2 I = sqrt(X)/4 - rho_c(0) + (2c/(pi X)) int h(s) K(t) ds,
  K(t) = -Im[(1+w*t)^(-3)] = (3 sqrt(3)/2) t(1+t)/(1+t+t^2)^3.
Here rho_c(0) = sqrt(3) c^(1/3) u(0)/(2*pi).

A useful sign and size check: u'=u^2-s. For s>0, subtract sqrt(s)
and then compare u with v=sqrt(s)+1/(4s). The two differences solve
  h'=(u+sqrt(s))*h-1/(2sqrt(s)),
  (v-u)'=(u+v)*(v-u)-5/(16s^2).
Integrating backwards from infinity gives 0<h<1/(4s) and
  0<v-u<=5/(32s^(5/2)),
since u+v >= 2sqrt(s). Also int K(t)/t dt=pi/3 on (0,infinity):
expand 1/[t(1+w*t)^3] in partial fractions and take -Im.
Thus the next correction is positive and bounded by c/(6X^3).
Subtracting that term, using K(t)<=3sqrt(3)t/2 and integrating
  s(v-u) <= min(1/4,5/(32s^(3/2)))
on (0,1) and (1,infinity) yields
  0 < sqrt(X)/4 - rho_c(0) + c/(6X) - X^2 I
    <= (27 sqrt(3)/(16 pi)) c^(5/3) / X^2.
All these statements concern this integral, not additional phase errors.
"""
from math import cos, fsum, gamma, log, pi, sqrt


W = complex(0.5, sqrt(3)/2)
A = W.conjugate()
U0 = 3**(1/3)*gamma(2/3)/gamma(1/3)


def require(ok, details):
    if not ok:
        raise ArithmeticError(details)


def horner(coefficients, z):
    value = 0
    for a in reversed(coefficients):
        value = a+z*value
    return value


def gauss(n):
    """Gauss-Legendre nodes and weights on (0,1) by Newton iteration."""
    pairs = []
    for i in range(n):
        t = cos(pi*(i+0.75)/(n+0.5))
        for _ in range(12):
            p, q = 1.0, t
            for k in range(2, n+1):
                p, q = q, ((2*k-1)*t*q-(k-1)*p)/k
            slope = n*(p-t*q)/(1-t*t)
            t -= q/slope
            if abs(q/slope) < 2e-16:
                break
        pairs.append(((1+t)/2, 1/((1-t*t)*slope**2)))
    require(abs(fsum(v for _, v in pairs)-1) < 1e-13, "quadrature weights")
    return pairs


def asymptotic_coefficients(degree):
    # u(z) = sqrt(z) sum a_k z^(-3k/2), via u'=u^2-z.
    a = [1.0]
    for k in range(degree):
        cross = sum(a[j]*a[k+1-j] for j in range(1, k+1))
        a.append((1-3*k)*a[k]/4-cross/2)
    require(a[:3] == [1, 0.25, -5/32], "tail coefficients")
    return a


def samples(direction, refinement):
    # Evaluate the Riccati solution on z=direction*s, s>=0. At large s
    # use the recessive asymptotics. Move BACKWARDS towards 0 by Taylor
    # series; forward propagation excites the growing solution.
    n = 10+2*refinement
    rule = gauss(n)
    tail = asymptotic_coefficients(12+2*refinement)
    deriv = [(1-3*k)*v/2 for k, v in enumerate(tail)]
    cutoff = 16
    samples = []
    # Tail substitution s=1/v^2; reach infinity without a hard cutoff.
    spacing = 1/(sqrt(cutoff)*32*refinement)
    for i in range(32*refinement):
        for r, weight in rule:
            v = (i+r)*spacing
            s = 1/(v*v)
            root = (direction*s)**0.5
            arg = root**(-3)
            du = horner(deriv, arg)/root
            h = horner(tail[1:], arg)*arg*root
            samples.append((s, weight*2*spacing/v**3, du, h))
    root = (direction*cutoff)**0.5
    u = root*horner(tail, root**(-3))
    step = 1/(8*refinement)
    for i in range(cutoff*8*refinement, 0, -1):
        s = i*step
        coeff = [u]
        for k in range(16+2*refinement):
            conv = sum(coeff[j]*coeff[k-j] for j in range(k+1))
            z = direction*s if k == 0 else direction if k == 1 else 0
            coeff.append(direction*(conv-z)/(k+1))
        for r, weight in rule:
            # h(s) contains sqrt(s). On the final cell use x=step*r^2
            # to keep the integrated remainder smooth at the origin.
            if i == 1:
                x = step*r*r
                weight *= 2*r
            else:
                x = s-r*step
            value = horner(coeff, x-s)
            samples.append((x, weight*step, value*value-direction*x,
                            value-(direction*x)**0.5))
        u = horner(coeff, -step)
    require(abs(u-U0) < 3e-13, ("initial slope", u, U0))
    return samples


def integral(x, c, vertical, rotated):
    """All returned integrals are multiplied by X^2 to expose the correction."""
    scale = c**(2/3)/x
    factor = c**(1/3)/pi
    rho = factor*U0*sqrt(3)/2
    # z=i*c^(2/3)*s in the original integral, with no rotation.
    direct = -factor*fsum(w*(A*A*du/(1+1j*scale*s)**2).real
                           for s, w, du, _ in vertical)
    positive = []
    remainder = []
    for s, weight, du, h in rotated:
        t = scale*s
        d = 1+t+t*t
        positive.append(weight*du*sqrt(3)/2*(1+2*t)/d**2)
        remainder.append(weight*h*3*sqrt(3)/2*t*(1+t)/d**3)
    ray = factor*fsum(positive)
    two_terms = sqrt(x)/4-rho
    parts = two_terms+2*c*fsum(remainder)/(pi*x)
    return direct, ray, parts, rho


def main():
    cases = [(x, 2.0) for x in (1, 4, 16, 64, 256, 1024)]
    cases += [((1.5*log(t))**(2/3), 2-1/t) for t in (16, 256, 65536)]
    previous = {}
    error = 0
    print("X          c           X^1.5 I    sqrt(X)/4-X^2 I   X^3 remainder  / c")
    for refinement in (1, 2):
        vertical = samples(A*1j, refinement)
        rotated = samples(1.0, refinement)
        for x, c in cases:
            value, ray, parts, rho = integral(x, c, vertical, rotated)
            error = max(error, abs(value-ray), abs(value-parts),
                        abs(value-previous.get((x, c), value)))
            previous[x, c] = value
            second = sqrt(x)/4-value
            third = x*(rho-second)/c
            require(value > 0 and 0 < third < 1/6, ("sign", x, c, value, third))
            require(0 < (1/6-third)*x/c**(2/3) < 27*sqrt(3)/(16*pi),
                    ("remainder", x, c, third))
            if refinement == 2:
                print(f"{x:9.4f}  {c:10.7f}   {value/sqrt(x):.8f}   "
                      f"{second:14.10f}      {third:14.10f}")
    require(error < 1e-10, ("methods disagree", error))
    print("Targets:", 1/4, sqrt(3)*2**(1/3)*U0/(2*pi), 1/6)
    print(f"PASS: {len(cases)} cases, maximum discrepancy in X^2 I = {error:.3g}.")
    print("Floating-point quadrature only; not a check of the full phase formula.")


if __name__ == "__main__":
    main()
