"""Rational enclosures for the optimal constant in the one-row entropy test.

Run with the standard library, using rect_limit.py from the same folder.
No floating-point or external libraries.
"""
from fractions import Fraction as Q
from rect_limit import add, inv, logarithm, mul, output, power_b, require

P = Q("3.5513222211459043"), Q("3.5513222211459044")
X = Q("0.299198152117177"), Q("0.299198152117178")


def gap(x, p):
    b = 1-x
    return add(mul(x, logarithm(1/x)),
               mul(1/p-1, b, add(1, mul(-1, power_b(x, p)))))


def slope(x, p=P):
    # Reuse the outward-rounded bounds for 1/2 <= 1-x < 1.
    bpower = power_b(x, p[1])[0], power_b(x, p[0])[1]
    return add(logarithm(1/x), -1,
               mul(add(1, mul(-1, inv(p))),
                   add(1, mul(-1, add(p, 1), bpower))))


def certify():
    x0, x1 = X
    p0, p1 = P
    require(3 < p0 < p1 < 4 and 0 < x0 < x1 < Q(1, 2), "domain")
    # g_xx = -1/x + (p^2-1)(1-x)^(p-1).
    curvature = -1/x0 + (p0*p0-1)*power_b(x1, p1-1)[0]
    require(curvature > 0, "curvature")
    left, right = slope(x0), slope(x1)
    require(left[1] < 0 < right[0], "contact width")
    x = (x0+x1)/2
    radius = (x1-x0)/2
    err = radius*max(-left[0], right[1])
    margin = gap(x, p0)[0]-err
    require(margin > 0, "nonnegative lower test")
    negative = gap(x, p1)[1]
    require(negative < 0, "failed upper test")
    print("p_ent", *output(P, 16))
    print("alpha_ent", *output(X, 15))
    print("positive margin at lower test exceeds", output(margin, 22)[0])
    print("negative gap magnitude at upper witness exceeds", output(-negative, 22)[0])
    print("PASS: entropy-test threshold (not an upper bound for all shapes).")


if __name__ == "__main__":
    certify()
