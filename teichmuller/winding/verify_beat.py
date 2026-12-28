"""Exact arithmetic checks for beat.md; Python 3.11+, standard library.

The input phase is theta/pi. We test angular classifications, circular
symmetries, and the equality cases in the Vandermonde bound. No floating
point, boundary solver, or numerical fabrication scale is used here.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, isqrt, lcm
import sys


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def cosine_sign(n, d):
    """Sign of cos(pi*n/d) for d>0, including exact zeros."""
    remainder = (2*n) % (4*d)
    if remainder == d or remainder == 3*d:
        return 0
    return 1 if remainder < d or remainder > 3*d else -1


def angular_data(k, count, phase):
    """Individual doubled satellite fluxes, before simplifying the orbit."""
    a, b = phase.numerator, phase.denominator
    denominator = b*count
    numerators = [k*(a*count + 2*j*b) for j in range(count)]
    raw = tuple(cosine_sign(v, denominator) for v in numerators)
    # In pi units, the distance from k*angle to the nearest half integer.
    distance = Q(min(abs((2*v) % (2*denominator) - denominator)
                     for v in numerators), 2*denominator)
    return raw, distance


def preserving_shifts(word):
    """Test directly, without assuming a predicted period."""
    doubled = word+word
    return [s for s in range(1, len(word)+1) if doubled.startswith(word, s)]


def minimum_period(values):
    return next(s for s in range(1, len(values)+1)
                if values[s:]+values[:s] == values)


def check_word(k, count, raw, sign_h):
    require(0 not in raw, "a wall site is on a switch")
    bits = "".join("0" if v == 1 else "1" for v in raw)
    shifts = preserving_shifts(bits)
    z = sum(raw)
    g = gcd(k, count)
    m = count//g
    require(shifts == list(range(m, count+1, m)), (k, count, bits, shifts))
    require(len(shifts) == g, "shift count")
    require(preserving_shifts(bits.translate(str.maketrans("01", "10"))) == shifts,
            "the shift group must survive global complementation")
    if m % 2:
        require(sign_h != 0, "odd reduced orbit cannot have zero harmonic here")
        require(z == g*(-1)**((m-1)//2)*sign_h, ("odd sum", k, count))
    else:
        require(z == 0, "opposite pairs must cancel")
        require(all(raw[(j+m//2) % count] == -v for j, v in enumerate(raw)),
                "extra geometric symmetry is a sign flip")
    # Inner alternating windings sum to k in either orientation.
    outer_winding = k+bits.count("1")
    require(z == 2*k+count-2*outer_winding, "closed contour")
    if count % 2:
        # Exchange the zeroth anchor with the outer circle.
        n_out = (2*k+count+1)//2 - outer_winding
        require(2*n_out-1 == z and abs(z) == g, "one-hole readout")
    return bits, z, shifts


def check_phase(k, count, phase):
    raw, distance = angular_data(k, count, phase)
    g, harmonic = gcd(k, count), lcm(k, count)
    m, a = count//g, k//g
    step = gcd(2, m)
    y = harmonic*phase
    require(harmonic == k*m == count*a, "harmonic")
    remainder = (y-Q(m, 2)) % step
    margin = min(remainder, step-remainder)
    require(m*distance == margin, ("distance", k, count, phase))
    require(raw.count(0) == (step*g if not margin else 0), "crossing count")
    if not margin:
        for j, v in enumerate(raw):
            if v:
                continue
            line = phase+Q(2*j, count)
            # Reflection about this radial line maps anchor h to l-h, l odd;
            # satellite j is fixed and other satellites map to 2*j-index.
            l = 2*k*line
            require(l.denominator == 1 and l.numerator % 2 == 1,
                    "axis must interchange even and odd anchors")
            require((2*line-2*phase)*count == 4*j, "satellite reflection")
        return margin, raw, None
    return margin, raw, check_word(k, count, raw, cosine_sign(y.numerator, y.denominator))


def floor_surd(a, b, c):
    """floor(a*sqrt(2)+b/c), with nonnegative integer a and c>0."""
    return (isqrt(2*(a*c)**2)+b)//c


def check_fixed_angle(k, count):
    # theta/pi=sqrt(2). cos(pi*x) has sign (-1)**floor(x+1/2).
    raw = tuple((-1)**floor_surd(k, 4*k*j+count, 2*count)
                for j in range(count))
    h = lcm(k, count)
    result = check_word(k, count, raw, (-1)**floor_surd(h, 1, 2))
    m = count//gcd(k, count)
    step = gcd(2, m)
    # Nearest point q/2 in M/2+step*Z to h*sqrt(2).
    n = (isqrt(8*h*h) - m + step)//(2*step)
    q = m+2*step*n
    scale = 8*max(k, count)**2
    # |2*h*sqrt(2)-q| > 1/scale. Use squares to avoid cancellation.
    require(q >= 0 and (8*h*h*scale**2 > (q*scale+1)**2 or
                        (q*scale >= 1 and 8*h*h*scale**2 < (q*scale-1)**2)),
            ("fixed angle clearance", k, count))
    return result


def check_anchor_equalities(limit):
    total = 0
    for k in range(1, min(limit, 8)+1):
        n = 2*k
        # The dot product of two Vandermonde rows vanishes iff their
        # distinct unit roots have ratio with kth power 1.
        def orthogonal(subset):
            return all((i-j)*k % n == 0 for i, j in combinations(subset, 2))
        good = []
        for pos in combinations(range(n), k):
            total += 1
            if orthogonal(pos) and orthogonal(set(range(n))-set(pos)):
                good.append(pos)
        require(good == [tuple(range(0, n, 2)), tuple(range(1, n, 2))],
                "two alternating equality cases")
    return total


def run_range(limit):
    balanced = check_anchor_equalities(limit)
    phases = collisions = odd_orbits = 0
    for k in range(1, limit+1):
        for count in range(1, limit+1):
            h, g = lcm(k, count), gcd(k, count)
            m, a = count//g, k//g
            check_fixed_angle(k, count)
            if m % 2:
                # u*m+v*2a=1, so an odd number of anchor shifts realizes
                # the half period, modulo satellite relabelling.
                u = pow(m, -1, 2*a)
                require(u % 2 and (1-u*m) % (2*a) == 0, "odd Bezout coefficient")
                odd_orbits += 1
            else:
                require(a % 2 == 1 and a*m+2*a*(-m//2) == 0, "zero sign shift")
            samples = []
            # y=H*theta/pi. Cover exact contacts and safe boundaries, and
            # eight interior points in one claimed period.
            for j in range(16):
                phase = Q(j, 8*h)
                margin, raw, result = check_phase(k, count, phase)
                phases += 1
                if result is None:
                    collisions += 1
                    continue
                require(margin >= Q(1, 8), "nonzero grid margin")
                if j % 2:
                    samples.append(result[1])
            require(len(samples) == 8, "interior grid")
            if m % 2:
                require(minimum_period(samples) == 8 and
                        all(samples[j] == -samples[j+4] for j in range(4)),
                        "signed angular harmonic")
            else:
                require(samples == [0]*8, "all sampled sums must cancel")
            if count % 2:
                require(check_phase(k, count, Q(0))[0] == Q(1, 2), "aligned odd ring")
    print(f"PASS: {balanced} balanced anchor sign patterns; k <= {min(limit, 8)}.")
    print(f"PASS: {limit**2} pairs with k,J <= {limit}; {phases} rational phases "
          f"({collisions} on a switch); {odd_orbits} odd reduced orbits.")
    print("PASS: fixed irrational phase, cyclic shift groups, sums, anti-periods, "
          "reflection indices and odd-J one-hole readout.")
    print("These are combinatorial checks. Analytic selection and the exact "
          "continuous period are proved in beat.md.")


def example(k, count, phase):
    threshold = Q(1, 16*max(k, count)**2)
    if phase == "sqrt2":
        result = check_fixed_angle(k, count)
        print(f"k={k}, J={count}, theta/pi=sqrt(2), margin > {threshold}")
    else:
        margin, raw, result = check_phase(k, count, phase)
        print(f"k={k}, J={count}, theta/pi={phase}, margin={margin}, "
              f"safe threshold for K={max(k, count)}: {threshold}")
        if result is None:
            print("Contact at indices", [i for i, value in enumerate(raw) if value == 0])
            print("Reflection gives distinct optimal winding vectors. No unique bit string.")
            return
        if margin < threshold:
            print("OUTSIDE THE GUARANTEED REGION: the following is only the ideal angle rule.")
    bits, z, shifts = result
    print("Satellite windings:", bits)
    print("Min positive shift:", shifts[0], "preserving shifts:", len(shifts), "Z:", z)
    if count % 2:
        print("After circle exchange, n_O =", (z+1)//2, "or", (1-z)//2)
    if (count//gcd(k, count)) % 2:
        print("Signed period divided by pi:", Q(2, lcm(k, count)))


def parse_phase(text):
    if text == "sqrt2":
        return text
    try:
        return Q(text)
    except (ValueError, ZeroDivisionError) as error:
        raise ValueError("expected a rational phase or sqrt2") from error


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=24)
    parser.add_argument("--example", nargs=2, type=int, metavar=("K", "J"))
    parser.add_argument("--phase", type=parse_phase, help="theta/pi: a rational number or sqrt2")
    argv = sys.argv[1:]
    # argparse otherwise reads e.g. -7/3 as an option, not a negative fraction.
    for i in range(len(argv)-2, -1, -1):
        if argv[i] == "--phase" and argv[i+1].startswith("-") and "/" in argv[i+1]:
            argv[i:i+2] = ["--phase="+argv[i+1]]
    args = parser.parse_args(argv)
    if args.limit < 1 or (args.example and min(args.example) < 1):
        parser.error("positive k, J and limit required")
    if args.example:
        example(*args.example, args.phase or Q(0))
    elif args.phase is not None:
        parser.error("--phase requires --example")
    else:
        run_range(args.limit)
