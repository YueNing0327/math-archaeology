"""A strict positive diagonal p=33 terrace certificate. Python 3.10+.

Run: python -B first_failure.py
Only integer and rational arithmetic. See first-failure.md for the proof.
"""

from fractions import Fraction as Q


P = 33
BETA = Q(1, P)
LAMBDA = Q(1, 25)
S = Q(4, 19)
T = S*S
A = 1-T
H = Q(1, 3750)
E = Q(3, 2600)
ETA = Q(1, 10**8)


def require(test, explanation):
    if not test:
        raise ArithmeticError(explanation)


def binom(b, k):
    result = Q(1)
    for j in range(k):
        result *= (b-j)/(j+1)
    return result


def integral(k, z=Q(1), start=Q(0)):
    """Integral of g(z,x) from start to 1: even k lower, odd k upper."""
    z, start = Q(z), Q(start)  # Negative powers must not coerce ints to float.
    require(z >= 1 and 0 <= start < 1, "integral outside the stated range")
    return sum(binom(BETA, j)*LAMBDA**j*z**(1-P*j)
               * (1-start**(1+P*j))/(1+P*j) for j in range(k+1))


def slope(k):
    """Integral defining D: odd k lower, even k upper."""
    return sum(binom(BETA-1, j)*LAMBDA**(j+1)/(1+P*(j+1)) for j in range(k+1))


def outward(value, upper=False, digits=18):
    unit = 10**digits
    scaled = value*unit
    count = -((-scaled)//1) if upper else scaled//1
    sign = "-" if count < 0 else ""
    count = abs(count)
    return f"{sign}{count//unit}.{count%unit:0{digits}d}"


def bounds(k, j):
    require(k > 0 and k % 2 == 0 and j > 0 and j % 2 == 1,
            "wrong truncation parity")
    floor, ceiling = slope(j), slope(j+1)
    require(0 < floor <= ceiling, "positive slope required")
    gap = max(abs(E-floor), abs(E-ceiling))
    penalty = gap**2/(3*min(E, floor))
    lower = integral(k)+2*E-penalty

    # Bound the cost of missing coordinates by integrating the side
    # correction in the active variable (y for x-walls, z for y-walls).
    c = 2*ETA*(1+H)
    side_error = c*c/(2*E)*(1+Q(1, P*(P-2)))
    error = ETA**P/P+(2+2*H+T)*side_error
    top = integral(k+1)+S*(integral(k+1, 1+H, A)-integral(k, 1, A))
    walls = 2*E+2*E*H*(S*S+T*(1+H/2))
    volume = 1+H*S*T
    upper = (top+walls+error)/volume
    require(all(isinstance(x, Q) for x in (top, walls, error, lower, upper, penalty)),
            "all intermediate costs must be rational")
    return lower, upper, penalty, error


def main():
    require(0 < LAMBDA < 1 and 0 < T < S < 1 and min(E, ETA, H) > 0,
            "invalid terrace or weights")
    # Opposite signs of the exponents in integral and slope are deliberate.
    # Recheck with four more terms per series to ensure nested bounds.
    lower, upper, penalty, error = bounds(6, 3)
    refined_lower, refined_upper, _, _ = bounds(10, 7)
    require(refined_lower >= lower and refined_upper <= upper, "refinement")
    # Independent slope identity by integration by parts: M + D = g(1,1).
    require((integral(10)+slope(7))**P < 1+LAMBDA < (integral(11)+slope(8))**P,
            "slope identity")
    require(lower > Q("1.002342998107"), "lower bound for every box")
    require(upper < Q("1.002342997895"), "upper bound for this terrace")
    require(lower-upper > Q("2.12e-10"), "strict separation")
    require(penalty < Q("1.08e-12") and error < Q("3.56e-13"), "error budget")
    print(f"p={P} lambda={LAMBDA} a={A} t={T} s={S} h={H} e={E} eta={ETA}")
    print("box tangent penalty       <=", outward(penalty, upper=True))
    print("positive-weight surcharge <=", outward(error, upper=True))
    print("all axis-aligned boxes    >=", outward(lower))
    print("explicit terrace          <=", outward(upper, upper=True))
    print("guaranteed improvement    >=", outward(lower-upper))
    print("PASS: exact rational comparison; higher-order bounds nested.")


if __name__ == "__main__":
    main()
