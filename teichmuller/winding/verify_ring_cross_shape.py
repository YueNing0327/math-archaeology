"""Residue classes and finite-difference tests for the Airy endpoint exceptions.

Run with Python 3.9+; no local imports. See ring-cross-shape.md.
"""
import argparse
from collections import Counter
from fractions import Fraction
from math import comb, factorial


def set_precision(digits):
    global DIGITS, PRECISION, MODULUS, SIZE, CUTOFF
    DIGITS = digits
    CUTOFF = 4*(digits-1)
    PRECISION = digits+(CUTOFF-1)//4
    MODULUS = 5**PRECISION
    SIZE = 5*PRECISION


def require(ok, context):
    if not ok:
        raise ArithmeticError(context)


def entries(h, j):
    """Four diagonals of (2048/5) [U_2,U_3] on theta**j before evaluation."""
    m = h-j
    return (-45*j*(j-1),
            -2*j*(162*m*(m+1)+648*m+565),
            2*(-144*m*(m+1)-324*m+216*j*(m+2)),
            192*m-288*j)


def exact_prefix(i, readings, count):
    """Untruncated integer polynomials, rational evaluation at -1/4."""
    g = [0, -1] if i == 2 else [-5, 0, 48]
    for r in range(count):
        v = 0
        for j, x in enumerate(g):
            v = 4*v+(-1)**j*x
        require(v and v*pow(4, 1-len(g), MODULUS) % MODULUS == readings[r],
                ("exact prefix", i, r))
        nxt = [0]*(len(g)+1)
        for j, x in enumerate(g):
            for k, y in enumerate(entries(i-1+5*r, j), j-2):
                if y:
                    nxt[k] += x*y
        g = nxt


def transition(h):
    """One step in t = 4 theta + 1, retaining SIZE exponents modulo MODULUS."""
    # The operator has differential order <= 3 and degree gain <= 1.
    # Target degree >= j-3 thus needs only source theta degrees >= j-4.
    rows = []
    for j in range(SIZE):
        image = [0]*(j+2)
        for k in range(max(0, j-4), j+1):
            x = comb(j, k)*4**k
            for l, y in enumerate(entries(h, k), k-2):
                if y:
                    image[l] += x*y
        row = [0]*SIZE
        for k, x in enumerate(image):
            u = x*pow(4, -k, MODULUS) % MODULUS
            for l in range(max(0, j-3), min(k+1, SIZE)):
                row[l] += u*comb(k, l)*(-1)**(k-l)
        for k, x in enumerate(row):
            require(x % 5**max(0, j//5-k//5) == 0, ("valuation", h, j, k))
            require(not x % MODULUS or j-3 <= k <= j+1, ("band", h, j, k))
        rows.append([x % MODULUS for x in row])
    return rows


def times5(a, b):
    return [[sum(x*y for x, y in zip(r, s)) % 5 for s in zip(*b)] for r in a]


def check_return(rows, period):
    block = [[x % 5 for x in row[:5]] for row in rows[:5]]
    for i in range(0, SIZE, 5):
        require(block == [[x % 5 for x in row[i:i+5]] for row in rows[i:i+5]], "blocks")
    identity = [[int(i == j) for j in range(5)] for i in range(5)]
    power = identity
    for _ in range(period):
        power = times5(power, block)
    require(power == identity, ("period", period))
    print("block mod 5:", block, "period", period)


def readings_mod(i, period):
    # Every local entry is quadratic or less in the step number.
    mats = [transition(i-1+5*r) for r in range(3)]
    check_return(mats[0], period)
    rows = []
    for j in range(SIZE):
        band = []
        for k in range(max(0, j-3), min(SIZE, j+2)):
            a, b, c = (m[j][k] for m in mats)
            band.append((k, a, b-a, c-2*b+a))
        rows.append(band)
    inv = pow(4, -1, MODULUS)
    g = ([inv, -inv] if i == 2 else [-2, -6, 3])+[0]*(SIZE-i)
    out = []
    for r in range(CUTOFF*period):
        out.append(g[0] % MODULUS)
        v = [0]*SIZE
        for x, band in zip(g, rows):
            if x:
                for k, a, b, c in band:
                    v[k] += x*(a+b*r+c*(r*(r-1)//2))
        g = [x % MODULUS for x in v]
    return out


def polynomial(row):
    """Newton interpolation mod 5**DIGITS; terms from CUTOFF onward vanish."""
    p = [0]*CUTOFF
    falling = [1]
    for j in range(CUTOFF):
        power = 1
        unit = factorial(j)
        while unit % 5 == 0:
            power *= 5
            unit //= 5
        require(power <= 5**(PRECISION-DIGITS) and not row[0] % 5**((j+1)//2), ("difference", j))
        multiple = (row[0]//power)*pow(unit, -1, 5**DIGITS)
        for k, x in enumerate(falling):
            p[k] += multiple*x
        falling = [a-j*b for a, b in zip([0]+falling, falling+[0])]
        row = [(b-a) % MODULUS for a, b in zip(row, row[1:])]
    return [x % 5**DIGITS for x in p]


def evaluate(p, x):
    value = 0
    for a in reversed(p):
        value = x*value+a
    return value


def certify(i, period, counts, expected):
    y = readings_mod(i, period)
    exact_prefix(i, y, 501)
    classes = Counter()
    roots, multiple, lifted = [], [], []
    for r in range(period):
        p = polynomial(y[r::period])
        v = next(j for j in range(5) if any(x % 5**(j+1) for x in p))
        require(v <= 2, ("normalization", i, r))
        m = 5**(5-v)
        p = [x//5**v for x in p]
        d = max(j for j, x in enumerate(p) if x % 5)
        classes[v, d] += 1
        derivative = [j*x for j, x in enumerate(p) if j]
        for a in range(5):
            if evaluate(p, a) % 5:
                continue
            if evaluate(derivative, a) % 5:
                roots.append(r+a*period)
                inverse = pow(evaluate(derivative, a), -1, 5)
                modulus = 5
                for _ in range(1, DIGITS-v):
                    value = evaluate(p, a)
                    require(value % modulus == 0, ("lift step", r, a))
                    a += modulus*(-(value//modulus)*inverse % 5)
                    modulus *= 5
                require(evaluate(p, a) % modulus == 0, ("lift result", r, a))
                lifted.append(r+a*period)
            else:
                multiple.append((r, a))
                require(all(evaluate(p, b) % m for b in range(a, m, 5)),
                        ("multiple lift", i, r, a))
    require(classes == counts and len(roots) == expected, (i, classes, len(roots)))
    if DIGITS == 32:
        first = 8393488487768427610273 if i == 2 else 37866457407268278588803
        require(min(lifted) == first and 5*first+i > 4*10**22, ("first class", i))
    print(f"i={i}: classes={dict(sorted(classes.items()))}")
    print("excluded multiple roots (r, a):", multiple)
    print(f"at most one exception in each of {len(roots)} classes mod {5*period}:",
          sorted(roots))
    print(f"first allowed r at precision {DIGITS}: {min(lifted)}")


def compare():
    # Bounds proved in the separate geometric threshold argument.
    lo = Fraction("5.0749425176690577")
    hi = Fraction("5.0749425176690578")
    require(Fraction("0.109490044472344") < 1/hi < 1/lo < Fraction(1, 5), "contacts")
    require(Fraction(13, 66) < 1/hi, "weight 66")
    require(all(Fraction((w+3)//5, w) > 1/lo for w in range(67, 407)), "finite gap")
    require(Fraction(407-6, 5*407) > 1/lo, "tail gap")
    print("PASS: reciprocal comparison and cutoff 67.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wide", action="store_true", help="lift simple roots modulo 5**32 before normalization")
    set_precision(32 if parser.parse_args().wide else 5)
    certify(2, 248, {(0, 0): 198, (1, 0): 2, (1, 1): 8, (1, 2): 40}, 36)
    certify(3, 104, {(0, 0): 79, (1, 0): 1, (1, 1): 4, (1, 2): 19, (2, 4): 1}, 18)
    compare()
