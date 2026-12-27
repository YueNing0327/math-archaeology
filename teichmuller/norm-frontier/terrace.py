"""Exact rational checks for terrace.md. Run: python -B terrace.py

No floating point search, no third-party packages. The p=34 estimate uses
alternating Taylor bounds proved in the note, not numerical quadrature.
"""
from fractions import Fraction as Q


def require(claim, message):
    if not claim:
        raise ArithmeticError(message)


def decimal_bound(value, *, upper=False, digits=15):
    scale = 10**digits
    raw = -((-value * scale) // 1) if upper else (value * scale) // 1
    prefix = "-" if raw < 0 else ""
    return f"{prefix}{abs(raw)//scale}.{abs(raw)%scale:0{digits}d}"


def report(label, lower, upper):
    require(lower > upper, label + ": no strict separation")
    print(label)
    print("  all axis-aligned boxes >= " + decimal_bound(lower))
    print("  terrace                <= " + decimal_bound(upper, upper=True))
    print("  certified advantage    >= " + decimal_bound(lower - upper))


def binomial(exponent, index):
    result = Q(1)
    for k in range(index):
        result *= (exponent-k)/(k+1)
    return result


def verify_finite():
    p, beta = 34, Q(1, 34)
    lam, a, s, h = Q("0.01"), Q("0.96"), Q("0.2"), Q("0.001")
    e, eta = Q("0.00028431685"), Q("0.00000000001")
    t = 1-a
    require(0 < lam < 1 and 0 < h and 0 < s < 1 and 0 < a < 1,
            "invalid Taylor or geometry parameters")

    def integral(degree, z=Q(1), start=Q(0)):
        require(z >= 1 and 0 <= start < 1, "Taylor domain")
        return sum(binomial(beta, k)*lam**k*z**(1-p*k)
                   * (1-start**(p*k+1))/(p*k+1)
                   for k in range(degree+1))

    def derivative(degree):
        return sum(binomial(beta-1, k)*lam**(k+1)/(p*(k+1)+1)
                   for k in range(degree+1))

    derivative_floor, derivative_ceiling = derivative(3), derivative(4)
    require(0 < e < derivative_floor < derivative_ceiling, "slope comparison")
    lower = integral(4) + 3*e - derivative_ceiling
    top = integral(5) + s*(integral(5, 1+h, a)-integral(4, Q(1), a))
    sides = 2*e + 2*e*h*(s*s+t*(1+h/2))
    growth = 2*eta*(1+h)*(3+h*(2*s+t))
    upper = (top+sides+growth)/(1+t*s*h)
    require(lower > Q("1.00057701646"), "displayed p=34 lower bound")
    require(upper < Q("1.00057701620"), "displayed p=34 upper bound")
    require(lower-upper > Q("0.00000000026"), "displayed p=34 separation")
    report("Positive diagonal weights, p=34", lower, upper)

    p0 = 33
    L0 = (2+Q(1, p0))*t + (1-Q(1, p0))*(1-a**(p0+1))
    require(L0 > Q(4, 5) and 2*(s*s+t)/s == Q(4, 5),
            "limiting test at p=33")
    print("  L(33)                  >= " + decimal_bound(L0))


def verify_maximum():
    a, s, h, eta = Q("0.99"), Q(1, 4), Q("0.001"), Q("0.00000001")
    require(a*(1+h) < 1, "integration window")
    t, e = 1-a, (1-a*a)/(2*a)
    lower = a+3*e
    top_increase = a*h*h*s/2
    walls = 2*e*h*(s*s+t*(1+h/2))
    growth = eta*(1+h)*(3+h*(2*s+t))
    volume = 1+t*s*h
    gap = lower*volume - (lower+top_increase+walls)
    require(lower == Q(6733, 6600), "max coefficient")
    require(gap == Q(959513, 990000000000), "max unperturbed gap")
    require(growth < Q(4, 10**8), "max perturbation")
    upper = (lower+top_increase+walls+growth)/volume
    report("Positive diagonal weights, p=infinity", lower, upper)


if __name__ == "__main__":
    verify_maximum()
    verify_finite()
    print("PASS: all comparisons exact in rational arithmetic.")
