"""Rational endpoint certificates for ring-edge-crossing.md.

Proves inequalities on whole rectangles, not just a grid of sample points.
The infinite-sequence identities and comparison theorems are in the notes.
"""
from fractions import Fraction as Q
from itertools import pairwise


LOW, HIGH = Q(189, 100), Q(191, 100)
P, T, R = Q(11, 20), Q(2, 3), Q(7, 10)
CAP = Q(83, 200)


def require(condition, *details):
    if not condition:
        raise AssertionError(details)


def preliminaries(e):
    for left, right in [(0, P), (P, T), (T, R)]:
        forced = e*(left+1/right)+left**2/(1+Q(left))
        forced += sum(1/(j*right*(1+j*right)) for j in range(1, 25))
        require(forced > 2+2*e, "gap ratios", e, left, right)
    if e == LOW:
        # For t=1/x, g(x)/K(x)=t(1-t)(2e-(6e-5)t). The four
        # Bernstein coefficients on each interval bound this cubic.
        def value(t):
            return t*(1-t)*(2*e-(6*e-5)*t)

        def slope(t):
            return 2*e-2*(8*e-5)*t+3*(6*e-5)*t*t

        for i in range(32):
            u, v = Q(i, 32), Q(i+1, 32)
            require(max(value(u), value(u)+slope(u)/96,
                        value(v)-slope(v)/96, value(v)) < CAP, "g/K", i)


def gap_square(a, d):
    return (d/(a*(a+d)))**2


def weight(x, y):
    return 3/x**2+4/(x*y)+3/y**2


def local_coefficients(e):
    # Deliberately off equilibrium. The quadratic coefficient need not
    # vanish. For finite rows terminate the reciprocal list by a zero.
    for tail in [(), (Q(3, 2),), (Q(5, 3), Q(9, 4), Q(11, 2), Q(8))]:
        u = (Q(1),)+tuple(1/x for x in tail)+(Q(0),)
        s, s3, s4 = [sum(t**p for t in u) for p in (2, 3, 4)]
        d = sum((a-b)**2 for a, b in pairwise(u))
        v = sum((a-b)**2*(3*a*a+4*a*b+3*b*b) for a, b in pairwise(u))
        g = sum(2*e*t**3-(6*e-5)*t**4 for t in u[1:])
        w0 = -1+sum(a*b for a, b in pairwise(u))
        w2 = -1+sum(a*b*(a*a+a*b+b*b) for a, b in pairwise(u))
        require(e*e-3*s+2*e*w0 == (2*e-3)*s-e*(3-e)-e*d, "constant")
        require(s*s-5*s4-2*e*s3+2*e*w2 == s*s-5-e-e*v-g, "quadratic")


def classify(e, p, upper_p, t, upper_t):
    """Return 1 if impossible, 2 if the sign is certified, 0 if undecided."""
    a, A = 1+p, 1+upper_p
    q, Qmax = p*t, upper_p*upper_t
    b, B = a+q, A+Qmax
    h2, c = (2*e-3)**2, e*(3-e)
    H = 2+2*e
    # Subtract the first two gap equations. Retain the first term
    # in the resulting positive tail. p(1-p)/(1+p) decreases here.
    necessary = H-e/upper_t-H*p*p+p*(1-p)/a-a/(B*(1+upper_t)*upper_t)
    if necessary < 0:
        return 1

    def g(x):
        return (2*e*x-(6*e-5))/x**4

    def k(x):
        return 1/(x*(x-1))

    def alpha(x, y):
        return 2*c-h2*weight(x, y)

    first, last = (p/a)**2, (upper_p/A)**2
    if e == LOW:
        # g increases and then decreases. Its only maximum is interior
        # exactly at x=(4e-10/3)/e.
        peak = 2*(6*e-5)/(3*e)

        def gmax(x, y):
            return g(max(x, min(peak, y)))

        G = gmax(a, A)+gmax(b, B)+CAP*(H-e/upper_p-k(A)-k(B))
        second = (q/(A*B))**2
        third = gap_square(B, R*q)
        D = first+second+third
        require(alpha(Q(1), a) >= 0, "nonnegative coefficients")
        weighted = first*alpha(Q(1), a)+second*alpha(a, b)+third*alpha(b, b+R*q)
    else:
        # Beyond the fourth point g is positive. Its minimum on any
        # closed subinterval of the positive axis is at one of the ends.
        start = b+R*q
        require(g(start) > 0, "positive tail")
        G = min(g(a), g(A))+min(g(b), g(B))
        G += sum(min(g(start), g(B+j*Qmax)) for j in range(1, 13))
        second = (Qmax/(a*b))**2
        third = gap_square(B, R*q)
        tail = Qmax/(3*b**3)
        D = last+second+tail
        require(alpha(A, B) > 0, "second coefficient")
        weighted = max(first*alpha(Q(1), A), last*alpha(Q(1), A))
        weighted += second*alpha(A, B)+2*c*tail-h2*third*weight(B, B+Qmax)
    sign = c*c-h2*(5+e+G)+e*e*D*D+e*weighted
    return 2 if (sign > 0 if e == LOW else sign < 0) else 0


def cover(e):
    local_coefficients(e)
    preliminaries(e)
    pending = [(P, Q(1), T, Q(1), 0)]
    counts = [0, 0, 0]
    deepest = 0
    while pending:
        p, upper_p, t, upper_t, depth = pending.pop()
        deepest = max(deepest, depth)
        result = classify(e, p, upper_p, t, upper_t)
        counts[result] += 1
        if result:
            continue
        require(depth < 32, "unresolved", e, p, upper_p, t, upper_t)
        if upper_p-p >= (upper_t-t)/3:
            mid = (upper_p+p)/2
            pending.extend([(p, mid, t, upper_t, depth+1),
                            (mid, upper_p, t, upper_t, depth+1)])
        else:
            mid = (upper_t+t)/2
            pending.extend([(p, upper_p, t, mid, depth+1),
                            (p, upper_p, mid, upper_t, depth+1)])
    require(counts[0]+1 == counts[1]+counts[2] and counts[2] > 0, "tree")
    print(f"PASS: eta={e}, {counts[1]} excluded, {counts[2]} sign-certified, "
          f"max depth {deepest}.")


if __name__ == "__main__":
    cover(LOW)
    cover(HIGH)
