"""Exact resonant cycle checks and a small positive rational improvement.

python -B kempe/observability/resonance.py
python -B kempe/observability/resonance.py --sweep

Indices start at 0 and gains refer to the squared response. All decisions
use integers/Fractions. Optional n<=200 checks compare harmonic signs with
the proposed classification; they do not imply its all-n or local claims.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from math import isqrt

if __package__:
    from . import cycles
else:
    import cycles


# Every pair of integers below represents a closed interval divided by SCALE.
SCALE = 10**22
PI = 31415926535897932384626


def ceildiv(a, b):
    return -((-a)//b)


def cosine_table(n):
    """Enclose cos(2*pi*j/n) by outward-rounded integer Taylor arithmetic.

    Fold to [0,pi].  For z in this interval the cosine terms decrease in
    magnitude from degree 2 on. Sum through degree 34 below and 36 above.
    """
    table = [(SCALE, SCALE)]
    denominator = (n*SCALE)**2
    for j in range(1, n//2+1):
        left = (2*j*PI)**2
        right = (2*j*(PI+1))**2
        low = high = term_lo = term_hi = SCALE
        for k in range(1, 19):
            divisor = denominator*(2*k)*(2*k-1)
            term_lo = term_lo*left//divisor
            term_hi = ceildiv(term_hi*right, divisor)
            if k % 2:
                low -= term_hi
                high -= term_lo
            else:
                if k < 18:
                    low += term_lo
                high += term_hi
        assert low < high
        table.append((low, high))
    return [table[min(j, n-j)] for j in range(n)]


def spectrum(cosines):
    return [(2*SCALE-2*hi, 2*SCALE-2*lo) for lo, hi in cosines]


def resolvent(values, m):
    """Bounds for a_j/(a_m-a_j), monotone in both nonnegative inputs."""
    n = len(values)
    lower, upper = values[m]
    result = []
    for j, (lo, hi) in enumerate(values):
        if j in (m, n-m):
            result.append(None)
        else:
            assert lo >= 0 and (upper-lo)*(lower-hi) > 0
            result.append((lo*SCALE//(upper-lo), ceildiv(hi*SCALE, lower-hi)))
    return result


def harmonics(r, m):
    """Iterate only the nonredundant p. Integer endpoints bound 2*H_p."""
    n = len(r)
    for p in range(1, n//2+1):
        u, v = r[(m+p) % n], r[(m-p) % n]
        if u is not None and v is not None:
            yield p, u[0]+v[0], u[1]+v[1]


def constants():
    # The two pi bounds are consecutive alternating sums for
    # 4*(arctan(1/2)+arctan(1/3)).
    assert (F(PI, SCALE) < cycles.pi_bound(42) < cycles.pi_bound(43)
            < F(PI+1, SCALE))
    c = cosine_table(56)
    # sin(pi/7)=cos(5*pi/14), sin(pi/28)=cos(13*pi/28).
    u, v = c[10], c[13]
    assert 0 < u[0] <= u[1] and 0 < v[0] <= v[1]
    sqrt_three_upper = isqrt(3*SCALE**2)+1
    lower = F(2*u[0]**2, sqrt_three_upper*v[1])
    upper = F(2*SCALE, SCALE+u[0])
    assert lower > F(193, 100) and upper < F(7, 5)
    print("General constants: first ratio > 1.93, second ratio < 1.4.")

    cosines = cosine_table(22)
    a = spectrum(cosines)
    r = resolvent(a, 4)
    assert all(max(abs(x) for x in pair)*100 < 315*SCALE for pair in r if pair)
    assert 0 < r[3][0] and 100*r[3][1] < 145*SCALE
    assert -100*r[11][1] > 141*SCALE
    listed = tuple(harmonics(r, 4))
    assert [p for p, _, _ in listed] == [1, 2, 3, 4, 5, 6, 7, 9, 10, 11]
    for p, lo, hi in listed:
        if p == 7:
            assert 28*SCALE < 1000*lo <= 1000*hi < 30*SCALE
        else:
            assert 100*hi < -104*SCALE
    print("n=22: |r|<3.15, 0<r_3<1.45, -r_11>1.41; "
          "0.014<H_{+/-7}<0.015; all other admissible H_p<-0.52.")
    return cosines, a[4], r[11]


def rounded_counts(cosines, r11, t, q):
    """Nearest integers to q*(1+2*t*cos(7i)-2*r_11*t^2*cos(8i))."""
    counts = []
    n = len(cosines)
    for i in range(n):
        u, v = cosines[7*i % n], cosines[8*i % n]
        products = [x*y for x in r11 for y in v]
        lower = q*(1+2*t*F(u[0], SCALE)-2*t*t*F(max(products), SCALE**2))
        upper = q*(1+2*t*F(u[1], SCALE)-2*t*t*F(min(products), SCALE**2))
        z = round(lower)
        assert z-F(1, 2) < lower <= upper < z+F(1, 2)
        counts.append(z)
    # For the selected denominators rounding happens to preserve the mean.
    assert min(counts) > 0 and sum(counts) == n*q
    return tuple(counts)


def witnesses(cosines, am, r11):
    """Use strict integer inertia to bracket relative gains over equal weights.

    For the unrounded trigonometric path the eigenvalue changes by at most
    4*max |dp_i| <= 2/(n*q), hence relative gain changes by <= 2/(q*a_m).
    """
    n, b = 22, 7
    low = F(am[0], n*SCALE)
    high = F(am[1], n*SCALE)
    # Units: parts per billion of the squared equal-weight response.
    cases = [(20, 10**8, -71640, -71638),
             (100, 10**8, 2607, 2608),
             (42, 4*10**8, 8655, 8656),
             (42, 700, 10068, 10069)]
    for denominator, q, start, stop in cases:
        t = F(1, denominator)
        counts = rounded_counts(cosines, r11, t, q)
        w = tuple(F(x, n*q) for x in counts)
        assert sum(w) == 1 and min(w) > 0
        left = high*(1+F(start, 10**9))
        right = low*(1+F(stop, 10**9))
        inertias = [cycles.cycle_inertia(w, level) for level in (left, right)]
        assert left < right and cycles.at_index(inertias[0], b) > 0
        assert cycles.at_index(inertias[1], b) < 0
        if q >= 10**8:
            error_ppb = F(2*10**9*SCALE, q*am[0])
            assert (stop+error_ppb < 0 if start < 0 else start-error_ppb > 0)
        else:
            half = (734, 685, 678, 733, 694, 672, 729, 704, 669, 722, 713, 668)
            assert counts == half+half[-2:0:-1]
            level = F(53144622, 10**9)
            assert level > high*F(100001, 100000)
            assert cycles.cycle_inertia(w, level) == (7, 0, 15)
            assert cycles.signs_at([1]*22, [1]*22, w, level) == (7, 0, 15)
            print("Counts i=0..11:", half, "; reflect i=10..1, divide by 15400.")
            print("At 0.053144622: inertia (7, 0, 15); relative gain > 1/100000.")
        print(f"t={t}, q={q}: rounded relative gain in ({start}, {stop}) ppb; "
              f"inertia at endpoints: {inertias[0]}, {inertias[1]}")

def sweep():
    """Cross-check signs of every admissible H_p directly, not via a classifier."""
    positive = negative = checked = excluded = 0
    cases = improving = 0
    exceptional = []
    paired = []
    for n in range(3, 201):
        a = spectrum(cosine_table(n))
        for b in range(1, n):
            if not b % 2 or b == n-1:
                excluded += 1  # first-order or end mode; no H test here
                continue
            m = (b+1)//2
            r = resolvent(a, m)
            good = []
            single = False
            for p, lo, hi in harmonics(r, m):
                checked += 1
                if hi < 0:
                    negative += 1
                    continue
                assert lo > 0, ("ambiguous sign", n, m, p, lo, hi)
                positive += 1
                good.append(p)
                # A single harmonic can couple +m and -m in two steps
                # only through mode 0 or n/2. The zero mode costs nothing.
                coupling = 0
                for j in {(m+p) % n, (m-p) % n}:
                    if 2*j % n == 0:
                        coupling += max(abs(x) for x in r[j])
                if lo > coupling:
                    single = True
            cases += 1
            if n < 4*m:
                predicted = n != 4*m-1
            elif n == 4*m:
                predicted = False
            else:
                predicted = ((m in (4, 5) and n >= 22) or
                             (m == 6 and n >= 26) or m >= 7)
            assert bool(good) == predicted, (n, b, m, good, predicted)
            if not good:
                continue
            improving += 1
            if single:
                continue
            assert n == 6*m-2 and good == [2*m-1]
            # Combination with harmonic 1 cancels the off-diagonal term.
            # At p=2m-1 use amplitude 1, and at p=1 use u=-r_(n/2)/(2r_(m-1)).
            x, y, z = r[m-1], r[n//2], r[m+1]
            assert x[0] > 0 > y[1] and x[1]+z[1] < 0
            ulo, uhi = F(-y[1], 2*x[1]), F(-y[0], 2*x[0])
            minimum = x[0]+y[0]+uhi**2*(x[0]+z[0])
            maximum = x[1]+y[1]+ulo**2*(x[1]+z[1])
            if minimum > 0:
                paired.append((n, b))
            else:
                assert maximum < 0
                exceptional.append((n, b))
    assert cases+excluded == 19899
    assert checked == positive+negative
    assert exceptional == [(22, 7)] and paired == [(28, 9), (34, 11)]
    print(f"n=3..200: {cases} double-mode cases ({improving} with positive H); "
          f"{excluded} first-order/end-mode cases outside this H check.")
    print(f"{checked} distinct +/- harmonic tests: {positive} positive, {negative} negative.")
    print("Positive H but no certified single-harmonic improvement: "
          f"paired check succeeds at {paired}; exceptional {exceptional}.")
    print("This verifies signs and witnesses, not the general absence of other paths.")


if __name__ == "__main__":
    parser = ArgumentParser(description="Rational harmonic checks for the unit cycle")
    parser.add_argument("--sweep", action="store_true", help="check all double modes through n=200")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Assertions required; run without -O.")
    witnesses(*constants())
    if args.sweep:
        sweep()
