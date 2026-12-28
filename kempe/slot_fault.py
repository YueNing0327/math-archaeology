"""Diagnose one signed error in a Kempe endpoint sum (standard Python 3.11+).

python -B kempe/slot_fault.py 2 -0.75 -0.4330127018922193
python -B kempe/slot_fault.py 5 0.1 -0.002 --noise 0.005
python -B kempe/slot_fault.py --self-test

Exactly one nonzero additive error is assumed: baseline, one adjusted A_j
(j=1..n+1), or one raw c_j (j=1..n, NOT c_0). This is not a test for the
number of errors. The residual means measured endpoint minus nominal endpoint.
"""
import argparse
import cmath
import json
from math import atan2, cos, floor, hypot, isclose, isfinite, pi, sin, sqrt, ulp
import sys


# Angular comparisons within this guard are treated as ties or alignment.
GUARD = 32*ulp(pi)


def _parameters(n):
    if type(n) is not int or n < 2:
        raise ValueError("n must be an integer >= 2")
    N = n+1
    if N >= pi/(16*GUARD):
        raise ValueError("angular spacing too small for binary64 diagnostics")
    theta = pi/N
    r = 1/(1+2*cos(theta))
    return N, theta, r


def _project(N, r, angle, radius, number):
    # The polar angle is lifted to a signed integer multiple of pi/(2N).
    # The A_N ray, at pi+theta/2, is OPPOSITE to its canonical line direction.
    turns, k = divmod(number, 2*N)
    orientation = -1 if turns % 2 else 1
    if not k:
        kind, index, gain = "baseline", None, 1.0
    elif k % 2:
        kind, index, gain = "A", (k-1)//2 or N, sqrt(r*(1+r))
        if index == N:
            orientation *= -1
    else:
        kind, index, gain = "c", k//2, r*(1+r)
    error = abs(angle-number*(pi/(2*N)))
    amplitude = orientation*radius*cos(error)/gain
    if not isfinite(amplitude):
        raise ValueError("amplitude overflow; rescale both coordinates and the noise bound")
    return {"kind": kind, "index": index, "amplitude": amplitude, "gain": gain,
            "line": k, "angle_error_rad": error, "distance": radius*sin(error)}


def diagnose(n, dx, dy, noise=None):
    """Return two nearest line projections, with an optional absolute error test.

    'fit' is alignment within numerical resolution, not evidence that only
    one fault occurred. 'nearest' has no supplied noise bound. With a bound,
    'unique' means the ball reaches only the first line with a numerical
    safety margin. On the feasibility boundary we do not claim uniqueness.
    """
    N, theta, r = _parameters(n)
    radius = hypot(dx, dy)
    if not isfinite(radius) or radius == 0:
        raise ValueError("give a finite nonzero endpoint residual")
    if noise is not None and (not isfinite(noise) or noise < 0):
        raise ValueError("--noise must be a finite nonnegative radius")
    gap = theta/2
    angle = atan2(dy, dx)
    lower = floor(angle/gap)
    first, second = sorted(
        (_project(N, r, angle, radius, i) for i in (lower, lower+1)),
        key=lambda entry: entry["angle_error_rad"])
    tied = second["angle_error_rad"]-first["angle_error_rad"] <= GUARD
    result = {
        "n": n, "theta_rad": theta, "r": r, "spacing_rad": gap,
        "half_angle_rad": gap/2, "relative_noise_limit": sin(gap/2),
        "nearest": first, "next": second, "tied": tied,
    }
    if noise is None:
        status = "tie" if tied else ("fit" if first["angle_error_rad"] <= GUARD else "nearest")
    else:
        result["noise_bound"] = noise
        # Compare relative distances to avoid underflow on small residuals.
        bound = noise/radius
        d1 = sin(first["angle_error_rad"])
        d2 = sin(second["angle_error_rad"])
        if bound < d1-GUARD:
            status = "inconsistent"
        elif noise == 0:
            status = "fit"
        elif tied or bound >= d2-GUARD:
            status = "ambiguous"
        elif bound <= d1+GUARD:
            status = "borderline"
        else:
            status = "unique"
            # Orthogonal projection cannot amplify the endpoint error.
            result["amplitude_error_bound"] = noise/first["gain"]
    result["status"] = status
    return result


def _slots(c, r):
    # The first entry is unused. A_N has no c_N input.
    return [0, c[1]-2*r*c[0]] + [x-r*y for x, y in zip(c[2:]+[0], c[1:])]


def _bars(c0, slots, z, r, offset=0):
    # Independently add the two directed segments at each slot.
    endpoint = (1-r*r)*c0+offset
    power = 1
    for a in slots[1:]:
        endpoint -= r*a*power
        power *= z
        endpoint += a*power
    return endpoint


def _polynomial(c, z, r):
    # Expand as a polynomial first, without using angle identities.
    value = c[0]*(1+r*r-2*r*z)
    for j, raw in enumerate(c[1:], 1):
        value += raw*((1+r*r)*z**j-r*z**(j-1)-r*z**(j+1))
    return value


def _label(entry):
    return entry["kind"], entry["index"]


def _check_bars(n):
    N, theta, r = _parameters(n)
    z = cmath.exp(1j*theta)
    c = [((11*j+3) % 17-8)/4 for j in range(n+1)]
    a = _slots(c, r)
    initial = _bars(c[0], a, z, r)
    assert abs(initial-_polynomial(c, z, r)) < 1e-11
    # Also compare a full expansion off the unit circle.
    u = complex(-0.4, 0.6)
    assert abs(_bars(c[0], a, u, r)-_polynomial(c, u, r)) < 1e-11
    count = 0
    for delta in (-2.25, 1.75):
        readings = [("baseline", None, _bars(c[0], a, z, r, delta))]
        for j in range(1, N+1):
            changed = a.copy()
            changed[j] += delta
            readings.append(("A", j, _bars(c[0], changed, z, r)))
        for j in range(1, n+1):
            raw = c.copy()
            raw[j] += delta
            endpoint = _bars(raw[0], _slots(raw, r), z, r)
            assert abs(endpoint-_polynomial(raw, z, r)) < 1e-11
            readings.append(("c", j, endpoint))
        assert len(readings) == 2*N
        for kind, j, observed in readings:
            residual = observed-initial
            fit = diagnose(n, residual.real, residual.imag)["nearest"]
            assert _label(fit) == (kind, j)
            assert isclose(fit["amplitude"], delta, abs_tol=1e-11, rel_tol=0)
            assert fit["distance"] < 1e-11
            count += 1
    return count


def _check_noise(n):
    N, theta, r = _parameters(n)
    z = cmath.exp(1j*theta)
    unit = {("baseline", None): 1+0j}
    for j in range(1, N+1):
        unit["A", j] = (z-r)*cmath.exp(1j*(j-1)*theta)
        if j < N:
            unit["c", j] = unit["A", j]*(1-r*z)
    # Sort the actual response vectors modulo pi without using line indices.
    ordered = sorted(unit, key=lambda key: cmath.phase(unit[key]) % pi)
    assert len(ordered) == 2*N
    half = theta/4
    count = 0
    for i, label in enumerate(ordered):
        neighbor = ordered[(i+1) % len(ordered)]
        gap = abs((unit[label].conjugate()*unit[neighbor]).imag)/abs(unit[label])/abs(unit[neighbor])
        assert abs(gap-sin(theta/2)) < GUARD
        for sign in (-1, 1):
            actual = sign*unit[label]
            # Foot of the perpendicular from this signal to the decision boundary.
            boundary = actual*cos(half)*cmath.exp(1j*half)
            offset = boundary-actual
            threshold = abs(actual)*sin(half)
            assert abs(abs(offset)-threshold) < GUARD
            tie = diagnose(n, boundary.real, boundary.imag)
            assert tie["status"] == "tie"
            assert {_label(tie[k]) for k in ("nearest", "next")} == {label, neighbor}
            assert diagnose(n, boundary.real, boundary.imag, threshold)["status"] == "ambiguous"
            for fraction in (0.999, 1.001):
                test = actual+fraction*offset
                fit = diagnose(n, test.real, test.imag)
                assert _label(fit["nearest"]) == (label if fraction < 1 else neighbor)
            sample = actual+offset/2
            out = diagnose(n, sample.real, sample.imag, threshold*0.75)
            assert out["status"] == "unique" and _label(out["nearest"]) == label
            assert abs(out["nearest"]["amplitude"]-sign) <= out["amplitude_error_bound"]
            bad = diagnose(n, sample.real, sample.imag, threshold/8)
            assert bad["status"] == "inconsistent"
            count += 1
    return count


def verify():
    bars = sum(_check_bars(n) for n in range(2, 33))
    noise = sum(_check_noise(n) for n in [*range(2, 33), 63, 127, 511])
    # Positive A_N has a negative projection onto the canonical first line.
    out = diagnose(2, -0.75, -sqrt(3)/4)
    assert _label(out["nearest"]) == ("A", 3)
    assert isclose(out["nearest"]["amplitude"], 1.0)
    for args in [(1, 1, 0), (2, 0, 0), (2, 1, 0, -1), (3, float("inf"), 0)]:
        try:
            diagnose(*args)
        except ValueError:
            pass
        else:
            raise AssertionError(f"Invalid input accepted: {args}")
    print(f"Bar expansion vs polynomial: {bars} signed faults (n=2..32).")
    print(f"Neighbor/tie/noise tests: {noise} signed cases, through n=511.")
    print("Last-slot reversal, zero and invalid inputs checked.")


def main():
    parser = argparse.ArgumentParser(
        description="Identify one signed Kempe endpoint error; angles are in radians.",
        epilog=("The model assumes exactly one nonzero error: a horizontal baseline, "
                "one A_j (j=1..n+1), or one raw c_j (j=1..n, not c_0). "
                "Without a noise bound, an off-line observation gives only a nearest fit. "
                "A tie or ambiguous result never selects a unique fault. "
                "relative_noise_limit is relative to the UNKNOWN true signal norm. "
                "Run with no arguments to test."))
    parser.add_argument("n", type=int, nargs="?", help="degree, integer >= 2")
    parser.add_argument("dx", type=float, nargs="?", help="observed minus nominal x")
    parser.add_argument("dy", type=float, nargs="?", help="observed minus nominal y")
    parser.add_argument("--noise", type=float, metavar="E",
                        help="absolute Euclidean endpoint error bound, not per coordinate")
    parser.add_argument("--self-test", action="store_true", help="run all checks and exit")
    # argparse may treat a negative number such as -1e-9 as an option.
    argv = []
    for token in sys.argv[1:]:
        if token.startswith("-") and not token.startswith("--"):
            try:
                float(token)
            except ValueError:
                pass
            else:
                token = " "+token
        argv.append(token)
    args = parser.parse_args(argv)
    if not argv or args.self_test:
        if args.self_test and len(argv) > 1:
            parser.error("run --self-test by itself")
        if not __debug__:
            parser.error("run tests without -O")
        verify()
        return
    if None in (args.n, args.dx, args.dy):
        parser.error("supply n dx dy, or use --self-test")
    try:
        print(json.dumps(diagnose(args.n, args.dx, args.dy, args.noise),
                         allow_nan=False, indent=2))
    except (ValueError, OverflowError) as ex:
        parser.error(str(ex))


if __name__ == "__main__":
    main()
