"""Unequal ratios on a shared Liguine clock. Python 3.11+, standard library.

python -B kempe/unequal_clock.py
python -B kempe/unequal_clock.py --ratios 1/2 1/4 2/3 --errors 1 0 -1 2
python -B kempe/unequal_clock.py --ratios 1/2 1/4 2/3 --readings 1 2 3 4

The model is a fixed additive horizontal offset and fixed slot errors.
All angles in the API are radians. The calibration uses unrounded weights
and angles; the last node can be extremely close to pi.
"""
import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
import json
from math import atan2, cos, fsum, isfinite, pi, sin, sqrt
from random import Random
import sys


@dataclass(frozen=True)
class Node:
    psi: float
    gap_to_pi: float
    theta: tuple
    weight: float
    response: tuple


def _number(x):
    number = float(Q(x)) if isinstance(x, str) else float(x)
    if not isfinite(number):
        raise ValueError("require finite values")
    return number


def _vector(values, size):
    items = tuple(map(_number, values))
    if len(items) != size:
        raise ValueError(f"expected {size} values including the baseline")
    return items


def _angles(ratios, gap):
    """theta_j=arg z_j. Use gap=pi-psi even for nodes very near pi."""
    a, b = sin(gap/2), cos(gap/2)
    return tuple(2*atan2((1-r)*b, (1+r)*a) for r in ratios)


def _row(ratios, gap):
    half = complex(sin(gap/2), cos(gap/2))
    Z = 1+0j
    values, rates = [1.0], [1.0]
    for r in ratios:
        # 1+r*w = exp(i*psi/2)*den. Factor out 1-r instead of subtracting
        # two nearly equal directions in Z_j-r*Z_(j-1).
        den = complex((1+r)*half.real, -(1-r)*half.imag)
        scale = (1-r)*(1+r)
        values.append((Z*scale*half/den).real)
        rates.append(scale/(den.real**2+den.imag**2))
        Z *= den.conjugate()/den
    return tuple(values), fsum(rates)


def _node(ratios, k):
    # S(pi-gap) decreases. Up to 53 extra halvings are needed at r near one.
    lo, hi = 0.0, pi
    target = (k+0.5)*pi
    for _ in range(120):
        gap = (lo+hi)/2
        if gap == lo or gap == hi:
            break
        diff = fsum((pi, -gap, -target, *_angles(ratios, gap)))
        if diff > 0:
            lo = gap
        else:
            hi = gap
    gap = (lo+hi)/2
    response, rate = _row(ratios, gap)
    return Node(pi-gap, gap, _angles(ratios, gap), 1/rate, response)


class Clock:
    """Build one calibration rule, reusable for many vectors of readings."""

    def __init__(self, ratios):
        self.ratios = tuple(map(_number, ratios))
        if not self.ratios or any(not 0 < r < 1 for r in self.ratios):
            raise ValueError("at least one slot, all 0 < r_j < 1 in binary64")
        self.energy_weights = (1.0,)+tuple((1-r)*(1+r)/2 for r in self.ratios)
        self.nodes = tuple(_node(self.ratios, k) for k in range(len(self.energy_weights)))

    def response(self, psi):
        """The full row (1, B_1, ..., B_N) at a chosen clock angle."""
        if not 0 <= psi <= pi:
            raise ValueError("psi must be in [0,pi]")
        return self.response_from_gap(pi-psi)

    def response_from_gap(self, gap):
        """Prefer this to response(pi-gap) when the node is very close to pi."""
        if not 0 <= gap <= pi:
            raise ValueError("gap must be in [0,pi]")
        return _row(self.ratios, gap)[0]

    def sample(self, errors):
        """Synthetic readings, in increasing psi (decreasing gap_to_pi)."""
        errors = _vector(errors, len(self.nodes))
        return [fsum(a*b for a, b in zip(errors, row.response)) for row in self.nodes]

    def recover(self, readings):
        """Return [horizontal offset, e_1, ..., e_N] from the node readings."""
        readings = _vector(readings, len(self.nodes))
        return [fsum(row.weight*row.response[j]*x for row, x in zip(self.nodes, readings))/w
                for j, w in enumerate(self.energy_weights)]

    def energy(self, errors):
        errors = _vector(errors, len(self.nodes))
        return fsum(w*x*x for w, x in zip(self.energy_weights, errors))


# Exact independent checks, with polynomial coefficients in ascending powers.
def _times(a, b):
    c = [Q(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def _product(factors):
    ans = [Q(1)]
    for f in factors:
        ans = _times(ans, f)
    return ans


def _rem(a, V):
    """Remainder of a modulo monic V, padded through degree deg(V)-1."""
    d = len(V)-1
    v = list(a)+[Q(0)]*max(0, d-len(a))
    for i in reversed(range(d, len(v))):
        c = v[i]
        if c:
            for j, x in enumerate(V):
                v[i-d+j] -= c*x
    return v[:d]


def _inv_linear(r, V):
    """-(V(w)-V(-r))/((w+r)*V(-r)) is the inverse of w+r mod V."""
    q = [Q(0)]*(len(V)-1)
    q[-1] = V[-1]
    for i in reversed(range(1, len(q))):
        q[i-1] = V[i]-r*q[i]
    value = V[0]-r*q[0]
    assert value
    return [-x/value for x in q]


def check_exact(ratios):
    """Check the kernel identity and the full discrete Gram with no trig."""
    n = len(ratios)
    a = [(r, Q(1)) for r in ratios]
    b = [(Q(1), r) for r in ratios]
    P, B = _product(a), _product(b)
    # B is the common denominator; T_j=B*D_j.
    T = [B]
    scales = [Q(1)]
    for i, r in enumerate(ratios):
        factors = _product(a[:i]+b[i+1:])
        v = 1-r*r
        T.append([Q(0)]+[v*x for x in factors])
        scales.append(v)
        # Expand Z_j-r_j*Z_(j-1) separately.
        z1 = _product(a[:i+1]+b[i+1:])
        z0 = _product(a[:i]+b[i:])
        assert T[-1] == [x-r*y for x, y in zip(z1, z0)]
    kernel = [[sum(t[i]*t[j]/s for t, s in zip(T, scales))
               for j in range(n+1)] for i in range(n+1)]
    # (1-xy)*kernel = B(x)B(y)-xy P(x)P(y), coefficient by coefficient.
    for i in range(n+2):
        for j in range(n+2):
            x = kernel[i][j]-B[i]*B[j] if i <= n and j <= n else 0
            y = kernel[i-1][j-1]-P[i-1]*P[j-1] if i*j else 0
            assert x == y
    # V=B^2+w^2 P^2: all vertical nodes on the full circle.
    V = _times(B, B)+[0, 0]
    for i, x in enumerate(_times(P, P)):
        V[i+2] += x
    assert V[0] == V[-1] == 1
    ratio = B
    for r in ratios:
        ratio = _rem(_times(ratio, _inv_linear(r, V)), V)
    assert _rem(_times(ratio, P), V) == _rem(B, V)
    # On the unit circle B(w^-1)=w^-n P(w). Thus X_j=B*Re(D_j)
    # is represented by (T_j + (B/P) reverse(T_j))/2 in the quotient.
    X = []
    for t in T:
        x = _rem(t, V)
        y = _rem(_times(ratio, t[::-1]), V)
        X.append([(c+d)/2 for c, d in zip(x, y)])
    assert X[0] == _rem(B, V)
    # At each root w, w V'(w)=-2 B(w)^2 S'(psi). Mirror the half-circle
    # sum onto the full circle with factor 1/2. The leading-coefficient
    # Lagrange formula gives -[w^(deg V-1)] (X_i X_j / w mod V), which
    # equals the constant term of X_i X_j mod V since V(0)=1.
    for i in range(n+1):
        for j in range(i+1):
            exact = _rem(_times(X[i], X[j]), V)[0]
            assert exact == (0 if i != j else scales[i]/2 if i else 1)
    return (n+2)**2, (n+1)*(n+2)//2


def _bars(errors, ratios, angles):
    # Recombine adjacent slot movements into the forward rod lengths first.
    lengths = [x-r*y for x, y, r in zip(errors, errors[1:], ratios)]+[errors[-1]]
    total = 0.0
    terms = [lengths[0]]
    for x, theta in zip(lengths[1:], angles):
        total += theta
        terms.append(x*cos(total))
    return fsum(terms)


def _check_floating(clock, rng):
    n = len(clock.ratios)
    rows = clock.nodes
    assert all(x.gap_to_pi > y.gap_to_pi for x, y in zip(rows, rows[1:]))
    assert all(0 < x.gap_to_pi < pi and x.weight > 0 for x in rows)
    assert abs(fsum(x.weight for x in rows)-1) < 2e-12
    for k, row in enumerate(rows):
        assert abs(fsum((pi, -row.gap_to_pi, *row.theta, -(k+0.5)*pi))) < 2e-12
        assert clock.response_from_gap(row.gap_to_pi) == row.response
        norm2 = fsum(x*x/w for x, w in zip(row.response, clock.energy_weights))
        assert abs(row.weight*norm2-1) < 2e-12
    for j, a in enumerate(clock.energy_weights):
        for k in range(j+1):
            product = fsum(row.weight*row.response[j]*row.response[k] for row in rows)
            assert abs(product-(a if j == k else 0)) <= 2e-11*sqrt(a*clock.energy_weights[k])
    worst = 0.0
    for _ in range(12):
        errors = [rng.uniform(-1, 1) for _ in range(n+1)]
        readings = [_bars(errors, clock.ratios, row.theta) for row in rows]
        assert max(abs(a-b) for a, b in zip(readings, clock.sample(errors))) < 1e-11
        fitted = clock.recover(readings)
        worst = max(worst, max(abs(x-y) for x, y in zip(fitted, errors)))
        power = fsum(row.weight*y*y for row, y in zip(rows, readings))
        assert abs(clock.energy(errors)-power) < 2e-11
        # A bound on every scalar sample is also an energy bound on the error.
        noise = 1e-4
        noisy = clock.recover([x+rng.choice([-noise, noise]) for x in readings])
        diff = [x-y for x, y in zip(noisy, errors)]
        assert abs(diff[0]) <= noise+1e-11
        assert sqrt(clock.energy(diff)) <= noise+1e-11
        assert sqrt(fsum(x*x for x in diff[1:])) <= (noise+1e-11)/sqrt(min(clock.energy_weights))
    return worst


def _sweep(clock):
    # Independent uniform-psi midpoint integration of all response products.
    count = 4096
    data = [clock.response((i+0.5)*pi/count) for i in range(count)]
    for j, a in enumerate(clock.energy_weights):
        for k in range(j+1):
            est = fsum(row[j]*row[k] for row in data)/count
            assert abs(est-(a if j == k else 0)) < 1e-12


def verify():
    families = [
        [Q(1, 2)],
        [Q(1, 2), Q(1, 4), Q(2, 3)],
        [Q(2, 3)]*5,
        [Q(2, 5), Q(5, 6), Q(1, 3), Q(2, 5), Q(3, 4)],
        [Q(i, i+1) for i in range(1, 8)],
        [Q(1, 97), Q(999, 1000), Q(5, 6), Q(999, 1000)],
        [Q(1, 3), 1-Q(1, 2**20), Q(1, 3)],
    ]
    checks = [check_exact(f) for f in families]
    print(f"Exact: {sum(x for x, _ in checks)} telescope coefficients, "
          f"{sum(x for _, x in checks)} vertical-node Gram entries.")
    rng = Random(1877)
    cases = families+[
        [1-2**-53]*6,
        [1-2**-48, 1e-8, 0.2, 0.03, 0.99, 0.87, 0.5],
        [0.13, 1-2**-52, 0.7, 0.2, 1-2**-52],
        *[[rng.uniform(0.03, 0.98) for _ in range(n)] for n in (3, 7, 16, 32)],
    ]
    worst = max(_check_floating(Clock(seq), rng) for seq in cases)
    assert worst < 1e-11
    for seq in families[:5]:
        _sweep(Clock(seq))
    same = Clock([0.5]*5)
    for row in same.nodes:
        th = row.theta[0]
        for j, value in enumerate(row.response[1:], 1):
            assert abs(value-(cos(j*th)-0.5*cos((j-1)*th))) < 1e-13
    print(f"Five continuous sweeps; {12*len(cases)} mixed-error recoveries; "
          f"max absolute error {worst:.3g}.")
    print("Repeated ratios, r up to 1-2^-53, node weights and noise bounds passed.")


def main():
    parser = argparse.ArgumentParser(
        description="Calibrate one shared half-turn with unequal ratios (radians).",
        epilog="Numbers may be decimals or fractions. With no options, run all self-checks.")
    parser.add_argument("--ratios", nargs="+", metavar="R", help="slot ratios in chain order")
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--errors", nargs="+", metavar="E",
                        help="simulate horizontal offset, then slot errors 1..N")
    source.add_argument("--readings", nargs="+", metavar="Y",
                        help="measured minus nominal horizontal residuals in node order")
    parser.add_argument("--self-test", action="store_true")
    # Negative fractions and scientific notation must not be taken for options.
    argv = []
    for token in sys.argv[1:]:
        if token.startswith("-") and not token.startswith("--"):
            try:
                Q(token)
            except (ValueError, ZeroDivisionError):
                pass
            else:
                token = " "+token
        argv.append(token)
    args = parser.parse_args(argv)
    if not argv or args.self_test:
        if len(argv) > 1:
            parser.error("run --self-test by itself")
        if not __debug__:
            parser.error("run checks without -O")
        verify()
        return
    if not args.ratios:
        parser.error("supply --ratios or use --self-test")
    try:
        clock = Clock(args.ratios)
        output = {
            "ratios": clock.ratios,
            "angles": "radians; theta lists each z_j phase; near pi retain gap_to_pi",
            "order": "nodes increase in psi; errors = [offset, slot_1, ..., slot_N]",
            "nodes": [vars(row) for row in clock.nodes],
            "energy_weights": clock.energy_weights,
            "slot_noise_l2_gain": 1/sqrt(min(clock.energy_weights)),
        }
        if args.readings or args.errors:
            values = (_vector(args.readings, len(clock.nodes)) if args.readings
                      else clock.sample(args.errors))
            fit = clock.recover(values)
            output.update(readings=values, recovered=fit, recovered_energy=clock.energy(fit))
        print(json.dumps(output, indent=2, allow_nan=False))
    except (ValueError, OverflowError, ZeroDivisionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
