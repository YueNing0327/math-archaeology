"""Exact checks for a weighted-perimeter counterexample. Python 3.10+, no packages.

The certificate that *all* boxes cost at least the stated number uses the
convexity and centering arguments in counterexample.md, not a numerical grid.
"""

from fractions import Fraction as Q


def check(test, message):
    if not test:
        raise ArithmeticError(message)


def top_cost(s):
    """Mean of max(1, x+y) over [0,s]^2; here 1/2 < s < 1."""
    check(Q(1, 2) < s < 1, "wrong branch for top cost")
    return 1 + (2*s - 1)**3 / (6*s*s)


def box_cost(s):
    return 225*top_cost(s) + 8/s + 18


def box_derivative(s):
    return 225*(2*s - 1)**2*(s + 1)/(3*s**3) - 8/s**2


def trimmed_cost(s):
    area = s*s - (2*s - 1)**2/2
    return 225 + 16 + (8*s + 2*s*s)/area


def top_triangle(p, q):
    """Top triangle with vertices 0,p,q: signed area and weighted integral."""
    area = (p[0]*q[1] - p[1]*q[0])/2
    check(min(area, 1-sum(p), 1-sum(q)) >= 0, "triangle outside flat part")
    return area, 225*area


def direct_prism(s, trimmed):
    """Integrate planar faces in the first octant; no artificial axial cuts."""
    check(Q(1, 2) < s < 1, "wrong face topology")
    z = Q(0)
    polygon = [(s, z), (s, 1-s), (1-s, s), (z, s)]
    area = top = Q(0)
    for p, q in zip(polygon, polygon[1:]):
        a, price = top_triangle(p, q)
        area += a
        top += price
    if not trimmed:
        # Restore the omitted top triangle. Its cost is affine, so average
        # the vertex values rather than evaluating the closed integral.
        removed = (2*s-1)**2/2
        area += removed
        top += removed * 225*(1 + 1 + 2*s)/3
        polygon = [(s, z), (s, s), (z, s)]
    xcost = ycost = Q(0)
    for (x0, y0), (x1, y1) in zip(polygon, polygon[1:]):
        xm, ym = (x0+x1)/2, (y0+y1)/2
        # |nu_x| dS = |dy| dz on a vertical wall. z has mean 1/2.
        xcost += abs(y1-y0)*(8*xm+2*ym+4)
        ycost += abs(x1-x0)*(2*xm+8*ym+4)
    return 8*area, tuple(x/area for x in (xcost, ycost, top))


def main():
    t, s = Q(3, 5), Q(2, 3)
    check(box_derivative(t) == 0, "box stationarity")
    box = box_cost(t)
    competitor = trimmed_cost(s)
    check(box == Q(1543, 6) and competitor == 257, "candidate ratios")
    box_volume, box_terms = direct_prism(t, False)
    volume, terms = direct_prism(s, True)
    check(sum(box_terms) == box and sum(terms) == competitor, "face integrals")
    check(volume == Q(28, 9) and terms == (16, 16, 225), "trimmed faces")
    print("Best box: V =", box_volume, "P/V =", box)
    print("Trimmed prism: V =", volume, "P/V =", competitor)
    print("Directional costs per volume:", *terms)
    print("Strict gap:", box-competitor)

    # In the central square |x|, |y| <= 1/3 the local half-lengths
    # are exactly (s,s,1). Everywhere else its z-face costs at least 225.
    fraction = 8*Q(1, 3)**2/volume
    slice_floor = 225*(1 + fraction*(top_cost(s)-1))
    check(fraction == Q(2, 7) and slice_floor == 225+Q(25, 28), "slice test")
    print("z slice: actual =", terms[2], "proposed RHS at least", slice_floor)

    # Three-dimensional smoothing: max of <= 4 forms -> l^4096 norm.
    exponent = 4096
    gap_ratio = (box-competitor)/competitor
    lower_power = 1 + exponent*gap_ratio + Q(exponent*(exponent-1), 2)*gap_ratio**2
    check(lower_power > 4 and 225*gap_ratio < slice_floor-225, "smooth test")
    # Uniform in n>=4: at most 2^(n-1) forms, exponent 4096*n.
    higher_ratio = box/(competitor+Q(1, 24)) - 1
    check(1+4096*higher_ratio > 2, "higher-dimensional smoothing")
    print("Strictly convex analytic norms: comparison bounds PASS")

    epsilon = Q(1, 100)
    local, actual = Q(11, 10), Q(26, 25)
    check(local**2 < Q(5, 4) and actual**2 > 1+Q(1, 16)+epsilon**2,
          "central diagonal Euclidean slice")
    gain = epsilon*(local-actual)/4 - epsilon**2
    check(gain > 0, "diagonal Euclidean slice gap")
    print("Diagonal Euclidean slice: excess per octant >", gain)


if __name__ == "__main__":
    main()
