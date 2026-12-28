"""Inverse clock with one unlabelled deletion; use Python 3.10+, without -O.

python -B kempe/one_missing.py
python -B kempe/one_missing.py --degrees 41.422178 108.835366 171.351282 --error 0.000001

The CLI takes degrees, not radians. Its statements about a live clock are
conditional on one deletion and the stated absolute angular error. A missing
certificate does not prove ambiguity, or even existence of a matching model.
"""
import argparse
from fractions import Fraction as Q
from math import atan2, cos, degrees, factorial, fsum, pi, sin
from random import Random


def candidates(records, half_turn=180):
    """Trial insertions x and their common signed gaps D (sorted records)."""
    N = len(records)
    if N < 1:
        raise ValueError("need at least one observation")
    first = (-1)**N*(half_turn*Q(1, 2))
    x = [first+sum((-1)**i*angle for i, angle in enumerate(records))]
    gaps = [x[0]]
    for angle in records:
        gaps.append(angle-x[-1])
        x.append(2*angle-x[-1])
    gaps.append(half_turn-x[-1])
    return x, gaps


def feasible(gaps):
    """Last candidate is the true one for exact data from the model."""
    return [j for j in range(len(gaps)-1) if min(gaps[j:j+2]) > 0]


def certified(gaps, error):
    """Sufficient test, in the same units as gaps. May return None."""
    N = len(gaps)-2
    radius = [N*error]+[(N-1)*error]*N+[N*error]
    possible = feasible([g+b for g, b in zip(gaps, radius)])
    if possible:
        j = possible[-1]
        if all(gaps[i] > radius[i] for i in (j, j+1)):
            return j
    return None


# Exact angular enclosure. Machin's identity, alternating-series brackets
# for atan(1/m), then the Taylor formula for exp(i*x) on a real segment.
PI = Q("3.14159265358979323846")
PI_ERROR = Q(1, 10**19)
UNIT_ERROR = Q(2, 10**18)
SCALE = 10**18


def atan_interval(m):
    partial = sum(Q((-1)**i, (2*i+1)*m**(2*i+1)) for i in range(16))
    return partial, partial+Q(1, 33*m**33)


def check_constants():
    a, b = atan_interval(5)
    c, d = atan_interval(239)
    assert PI-PI_ERROR < 16*a-4*d < 16*b-4*c < PI+PI_ERROR < Q(16, 5)
    assert PI_ERROR+Q(16, 5)**35/factorial(35)+Q(1, SCALE) < UNIT_ERROR


def unit(angle):
    """Rational pair within UNIT_ERROR of exp(i*pi*angle/180)."""
    assert abs(angle) <= 180
    z = Q(angle)*PI/180
    a, b, term = Q(0), Q(0), Q(1)
    for i in range(35):
        if i % 2:
            b += term
        else:
            a += term
        term *= (-z if i % 2 else z)/(i+1)
    return Q(round(a*SCALE), SCALE), Q(round(b*SCALE), SCALE)


def multiply(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c


def event_sign(angle, ratios):
    # Sign of Re B after multiplying by the positive squared denominator.
    a, b = unit(angle)
    value = a, b
    for r in ratios:
        value = multiply(value, multiply((a+r, b), (1+r*a, -r*b)))
    radius = (2*len(ratios)+1)*UNIT_ERROR*(2+UNIT_ERROR)**(2*len(ratios))
    assert abs(value[0]) > radius
    return 1 if value[0] > 0 else -1


def ratio_polynomial(angles):
    """Ascending coefficients of (-1)^N Re_coeff(H)(-x)/(-x), drop H[0]."""
    N = len(angles)-1
    H = [(Q(1), Q(0))]
    for k, angle in enumerate(angles):
        root = unit((-1)**k*angle)
        out = [(Q(0), Q(0))]+H
        for i, term in enumerate(H):
            a, b = multiply(root, term)
            out[i] = (out[i][0]-a, out[i][1]-b)
        H = out
    return [(-1)**(N+i)*a for i, (a, _) in enumerate(H[1:])]


def coefficient_error(N, error):
    # Total angular error of a correctly restored table <= 2N*error.
    return (2+UNIT_ERROR)**N*(2*N*error*(PI+PI_ERROR)/180+(N+1)*UNIT_ERROR)


def value(coeffs, x):
    y = Q(0)
    for a in reversed(coeffs):
        y = y*x+a
    return y


def bracket(coeffs, bound, divisions):
    """Disjoint open intervals, each containing at least one true ratio."""
    intervals = []
    previous = None
    for i in range(divisions+1):
        x = Q(i, divisions)
        y = value(coeffs, x)
        if abs(y) <= bound:
            continue
        if previous is not None and (previous[1] > 0) != (y > 0):
            intervals.append((previous[0], x))
        previous = x, y
    return intervals


def solve(records, error, divisions=1000, show=True):
    records = sorted(map(Q, records))
    N = len(records)
    if not records or error < 0 or divisions < 1:
        raise ValueError("need at least one record, nonnegative error and positive grid size")
    if records[0] < 0 or records[-1] > 180:
        raise ValueError("angles must lie in [0, 180] degrees")
    x, gaps = candidates(records)
    j = certified(gaps, error)
    if show:
        print("Nominal insertion candidates:", feasible(gaps))
    if j is None:
        if show:
            print("No certificate for the missing index.")
        return None, []
    complete = records[:j]+[x[j]]+records[j:]
    coeffs = ratio_polynomial(complete)
    bound = coefficient_error(N, error)
    boxes = bracket(coeffs, bound, divisions)
    if show:
        print(f"If compatible: missing index {j}, angle = {x[j]} +/- {N*error} degrees.")
        print("Certified open ratio intervals:", ", ".join(f"({a},{b})" for a, b in boxes))
        if len(boxes) < N:
            print("These intervals do not separate all ratios.")
    return j, boxes


def exact_example():
    ratios = [Q(1, 4), Q(1, 2), Q(2, 3)]
    measured = list(map(Q, ["41.422178", "108.835366", "148.764470", "171.351282"]))
    error = Q("0.000001")
    # Exactly N+1 disjoint sign-change intervals account for all events.
    assert all(x+error < y-error for x, y in zip(measured, measured[1:]))
    for i, angle in enumerate(measured):
        assert event_sign(angle-error, ratios) == (-1)**i
        assert event_sign(angle+error, ratios) == -(-1)**i
    assert coefficient_error(3, error) < Q("0.00000084")
    for i in range(4):
        records = measured[:i]+measured[i+1:]
        j, boxes = solve(records, error, show=(i == 2))
        assert j == i and len(boxes) == 3
        assert all(a < r < b for (a, b), r in zip(boxes, ratios))
    print("Exact example: all four omissions certified, including both endpoints.")


# Separate binary64 diagnostics. These are not used in the exact certificate.
def events(ratios):
    result = []
    for k in range(len(ratios)+1):
        lo, hi = 0.0, pi
        for _ in range(64):
            x = (lo+hi)/2
            a, b = sin(x/2), cos(x/2)
            phase = x+fsum(2*atan2((1-r)*a, (1+r)*b) for r in ratios)
            if phase < (k+0.5)*pi:
                lo = x
            else:
                hi = x
        result.append(degrees((lo+hi)/2))
    return result


def diagnostics():
    rng = Random(1457)
    trials = 0
    for N in range(1, 13):
        for test in range(12):
            ratios = ([0.4]*N if test == 0 else
                      [rng.uniform(0.03, 0.97) for _ in range(N)])
            angles = events(ratios)
            for j in range(N+1):
                records = angles[:j]+angles[j+1:]
                x, gaps = candidates(records)
                assert feasible(gaps)[-1] == j
                assert abs(x[j]-angles[j]) < 1e-10
                assert certified(gaps, 1e-10) == j
                trials += 1
            R = [180-a for a in angles]+[0.0]
            n = N+1
            for i in range(N):
                deficit = R[i]-2*R[i+1]+R[i+2]
                assert R[i] <= (16*n*n+1)*R[i+2]+(8*n+1)*deficit
    print("Floating diagnostics:", trials, "omissions, 1..12 slots, including repeated ratios.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--degrees", nargs="+", type=Q, help="N recorded angles in degrees")
    parser.add_argument("--error", type=Q, default=Q(0), help="absolute error in degrees")
    parser.add_argument("--grid", type=int, default=1000, help="ratio search subdivisions")
    args = parser.parse_args()
    check_constants()
    if args.degrees is None:
        exact_example()
        diagnostics()
    else:
        solve(args.degrees, args.error, args.grid)
