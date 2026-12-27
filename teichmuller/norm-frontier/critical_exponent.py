"""Bound the sharp scalar transition for the signed-cut three-cycle test.

Python 3.10+, standard library, no floating-point calculations.
Root uniqueness and the geometry are proved separately in critical-exponent.md.
"""
from fractions import Fraction as Q


P_LOW = Q("32.03301528061119")
P_HIGH = Q("32.03301528061120")
T_LOW = Q("0.2108836419867717")
T_HIGH = Q("0.2108836419867719")


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def powers(alpha, p):
    """Rational lower and upper bounds on (1-alpha)^p."""
    f = p-32
    require(0 < f < 1 and 0 < alpha < Q(1, 2), "series input")
    term = total = Q(1)
    for j in range(1, 25):
        term *= alpha*(j-1-f)/j
        total += term
    omitted = term*alpha*(24-f)/25
    # All terms from index 1 on are negative, ratio of magnitudes < 1/2.
    integer_power = (1-alpha)**32
    return integer_power*(total+2*omitted), integer_power*total


def slope_bounds(t_lo, t_hi):
    """Enclose dG/dalpha over p in [P_LOW, P_HIGH], sqrt(alpha) in [t_lo,t_hi]."""
    low = powers(t_hi*t_hi, P_HIGH)[0]
    high = powers(t_lo*t_lo, P_LOW)[1]
    negative_lo = 1-(P_HIGH+1)*high
    negative_hi = 1-(P_LOW+1)*low
    require(negative_lo <= negative_hi < 0, "sign of the multiplier")
    return (2/t_hi-3+(1-1/P_HIGH)*negative_lo,
            2/t_lo-3+(1-1/P_LOW)*negative_hi)


def G_bounds(t, p):
    alpha = t*t
    base = 4*t-3*alpha
    factor = (1-1/p)*(1-alpha)
    low, high = powers(alpha, p)
    return base-factor*(1-low), base-factor*(1-high)


def show(x, upper=False, places=19):
    scale = 10**places
    raw = -((-x*scale)//1) if upper else (x*scale)//1
    sign = "-" if raw < 0 else ""
    return f"{sign}{abs(raw)//scale}.{abs(raw)%scale:0{places}d}"


def verify():
    require(32 < P_LOW < P_HIGH < 33 and 0 < T_LOW < T_HIGH < 1,
            "invalid threshold bracket")
    left = slope_bounds(T_LOW, T_LOW)[1]
    right = slope_bounds(T_HIGH, T_HIGH)[0]
    require(left < 0 < right, "minimum not bracketed")
    # The analytical shape argument places the unique interior local minimum here.
    low, high = slope_bounds(T_LOW, T_HIGH)
    max_abs = max(abs(low), abs(high))
    width = T_HIGH*T_HIGH-T_LOW*T_LOW
    middle = (T_LOW+T_HIGH)/2
    positive = G_bounds(middle, P_LOW)[0]-width*max_abs
    negative = G_bounds(middle, P_HIGH)[1]
    require(positive > 0 and negative < 0, "endpoint signs not separated")
    print("G' at left <= ", show(left, True))
    print("G' at right >=", show(right))
    print("G at lower p, local minimum >=", show(positive, places=23))
    print("G at upper p, witness <=", show(negative, True, places=23))
    print("p_c:", show(P_LOW, places=14), "< p_c <", show(P_HIGH, True, 14))
    print("sqrt(alpha*):", show(T_LOW, places=16), "to", show(T_HIGH, True, 16))
    print("alpha*:", show(T_LOW*T_LOW, places=17), "to",
          show(T_HIGH*T_HIGH, True, 17))
    print("PASS: rational enclosures, no fitted samples.")


if __name__ == "__main__":
    verify()
