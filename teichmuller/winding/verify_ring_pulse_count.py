"""Integer window certificates for ring-pulse-count.md. Standard library only.

The symbolic leading-term rule and the two criteria on M are inputs.
This code does not construct large motivic cuts or use floating point.
"""
from fractions import Fraction as Q
from math import ceil


def require(test, context):
    if not test:
        raise ArithmeticError(context)


def degrees(q, extra):
    # i=0 denotes Z_r; its built-in first 3 is included in the list.
    out = [] if extra else [4*q]
    for count in (2, 4):
        start = int(extra == 6 and count == 2)
        for i in range(start, q+1-count//2+int(extra == 6)):
            word = [3]*(count-1) + [8*(q-i)+extra-3*(count-1)]
            require(all(j >= 3 and j % 2 for j in word), ("odd leaves", q, i))
            require(i or word[0] == 3, "Z_r")
            require(8*i+sum(word) == 8*q+extra, "total shift")
            out.append(4*i+sum(j-1 for j in word))
    return sorted(out)


def check_degrees():
    for q in range(1, 81):
        require(degrees(q, 0) == list(range(4*q, 8*q, 2)), ("degrees", q))
        require(degrees(q, 6) == list(range(4*q+4, 8*q+4, 2)),
                ("discard top two", q))
    # Exact induction seed with the fixed alphabet 3,5,11.
    possible = set()
    for i in range(12):
        for a in range(30):
            for f in range(18):
                t, rem = divmod(88-8*i-3*a-5*f, 11)
                if (i or a) and t >= 0 and rem == 0:
                    possible.add(4*i+2*a+4*f+10*t)
    require(set(range(44, 80, 2)) <= possible, "fixed alphabet, q=1")
    # q -> q+1: add 11 to i or append eight 11's. The translated
    # intervals meet or touch because 44*q+80 <= 80*q+42+2 for q>=1.
    require((8*11, 4*11) == (88, 44) and (11*8, 10*8) == (88, 80),
            "translation steps")
    require(44+80 == 80+42+2 and 44 < 80, "translate overlap")
    print("PASS: consecutive even degrees and the 3,5,11 induction seed.")


def gap_budget(b, delta):
    require(b >= 3 and b % 2 and delta > 0 and delta % 2 == 0 and 2*delta < b,
            "window parameters")
    g = b-delta
    return 1+max(g*(b-1)-delta, g*(2*g-delta))


def threshold(r, b, delta, budget=None, fixed=False):
    """First W guaranteed by a whole block. The position index is W-1."""
    if budget is None:
        budget = gap_budget(b, delta)
    gain, step, loss = ((36*b-80*delta, 168, 164) if fixed else
                        (4*(b-2*delta), 16, 6))
    require(gain > 0 and r >= 1 and budget >= 0, "linear bound domain")
    q = ceil(Q(108*delta*r+budget+4*b+loss*delta, gain))
    return 319*r-3+step*max(q, 2)


def window(W, r, fixed):
    if fixed:
        q = (W-319*r+3)//168
        return 88*q, 36*q-4, 108*r+80*q-4
    q, s = divmod(W-319*r+3, 16)
    if s <= 9:
        return 8*q, 4*q-4, 108*r+8*q-4
    return 8*q+6, 4*q-4, 108*r+8*q


def check_parameters(b, delta):
    g = b-delta
    budget = gap_budget(b, delta)
    # At each ell the largest bad M is one of b-1 and 2*ell.
    bad = max(g*M-delta*ell for ell in range(1, g+1)
              for M in (b-1, 2*ell))
    require(bad+1 == budget, "bad-residue bound")
    for fixed in (False, True):
        if fixed and 20*delta >= 9*b:
            continue
        step = 168 if fixed else 16
        for r in (1, 2, 3, 19, 101):
            start = threshold(r, b, delta, fixed=fixed)
            for W in range(start, start+step):
                R, low, high = window(W, r, fixed)
                t = W-211*r-R
                require(2 <= low <= high < t and low % 2 == high % 2 == 0,
                        ("upper end", W, r))
                require(b*low-delta*t >= budget, ("lower end", W, r))
                R1, low1, high1 = window(W+step, r, fixed)
                t1 = W+step-211*r-R1
                require(t1-high1 == t-high and b*(low1-low) > delta*(t1-t),
                        "one block ahead")
                options = range(low, high+1, 2) if r == 1 else (low, high)
                for m in options:
                    k, remainder = divmod(t-m-1, g)
                    ell = remainder+1
                    M = m-k*delta
                    require(k >= 0 and 1 <= ell <= g and t == M+k*b+ell,
                            ("decomposition", W, m))
                    require(g*M == b*m-delta*t+delta*ell and M > b and M >= 2*ell+2,
                            ("fine window", W, m))
    slope = 319+Q(432*delta, b-2*delta)
    print(f"b={b}, delta={delta}: budget={budget}, slope={slope},",
          "W for r=1,2,3:", [threshold(r, b, delta) for r in (1, 2, 3)])


if __name__ == "__main__":
    check_degrees()
    require(1-Q(1, 2)/Q(9, 10) == Q(4, 9), "90 percent")
    require(1-Q(1, 2)/Q(10, 11) == Q(9, 20), "odd weights through 11")
    for params in ((27, 10), (49, 14), (57, 16), (89, 24)):
        check_parameters(*params)
    require(gap_budget(49, 14) == 1961, "principal example")
    require(108*14 == 18*84 and 4*(49-28) == 84, "affine coefficient")
    require(26*84 < 1961+4*49+6*14 <= 27*84, "constant")
    require(319+16*18 == 607 and 16*27-3 == 429, "principal bound")
    require(threshold(3, 49, 14) == 2250, "three endpoints")
    require(threshold(3, 27, 10, budget=27*58) == 3802, "coarse window")
    print("PASS: W >= 607*r+429 for the (49,14) certificate.")
