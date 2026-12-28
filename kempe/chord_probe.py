"""Single-pose inversion from alternate half-perimeter probes (stdlib).

    python -B kempe/chord_probe.py
    python -B kempe/chord_probe.py --demo
    python -B kempe/chord_probe.py --cells 3 --t 3 --H 1 --step 1/8 --readings -2/3 -1/3 -3/4 -3/8

The last line gives three ratios 1/2. The two complex pairs are the
unmarked endpoint and the endpoint with cell 2 marked (both relative to L_1).
Here t=tan(psi/2), w=exp(i psi).
No list of possible ratios is used in recover(). All computations binary64.
"""
import argparse
from cmath import isfinite, phase, rect
from dataclasses import asdict, dataclass
from fractions import Fraction
import json
from math import asinh, atan, cos, exp, fsum, log, pi, sin, sqrt, tan, tanh
from random import Random


def clock(t):
    if not 0 < t < float("inf"):
        raise ValueError("need 0 < tan(psi/2) < infinity")
    return (1+1j*t)/(1-1j*t)


def unit(z):
    if not isfinite(z) or not abs(z):
        raise ValueError("missing or undefined direction")
    return z/abs(z)


def endpoints(chord):
    """A-B=chord, |A|=|B|=1, 0 < arg(B/A) < pi fixes the midpoint sign."""
    length = abs(chord)
    if not 0 < length < 2:
        raise ValueError("need a nonzero, nondiametral chord of length below 2")
    midpoint = 0.5j*unit(chord)*sqrt((2-length)*(2+length))
    return midpoint+chord/2, midpoint-chord/2


@dataclass(frozen=True)
class Fit:
    ratios: tuple
    log_kappa: tuple
    chord_residual: float
    terminal_residual: float


def recover(n, w, H, step, readings):
    """O(n). Complex readings in order: baseline, marks at 2,4,... <= n.

    This is a direct inverse, not a least-squares projection. Noisy records
    can be incompatible with any physical chain. Check branch, residuals,
    prior interval and gaps before interpreting a noisy result.
    """
    if n < 1 or len(readings) != 1+n//2:
        raise ValueError("require baseline and exactly floor(n/2) marked endpoints")
    if not (isfinite(w) and abs(abs(w)-1) < 1e-12 and w.imag > 0):
        raise ValueError("w must be a unit complex number in the open upper semicircle")
    if not (0 < H < float("inf") and 0 < step < float("inf")):
        raise ValueError("need finite H > 0 and step > 0")
    if not all(map(isfinite, readings)):
        raise ValueError("need finite complex readings")
    factor = (1-w)/w
    terminal = 1-factor*readings[0]/H
    chords = [factor*(f-readings[0])/step for f in readings[1:]]
    points = [None]*(n+1)
    points[0], points[n] = 1+0j, unit(terminal)
    for j, chord in enumerate(chords, 1):
        a, b = endpoints(chord)
        points[2*j-1] = a
        if 2*j < n:
            points[2*j] = b  # Even n: baseline already supplies the final point.

    logs = []
    log_t = log(abs(1-w))-log(abs(1+w))
    for a, b in zip(points, points[1:]):
        z = b*a.conjugate()
        if not 0 < phase(z) < phase(w):
            raise ValueError("a recovered turn is outside (0,psi)")
        logs.append(log_t+log(abs(1+z))-log(abs(1-z)))
    ratios = tuple(tanh(x/2) for x in logs)
    if not all(0 < r < 1 for r in ratios):
        raise ValueError("a recovered ratio is outside (0,1) at this precision")

    # Re-synthesize from the reported ratios for a posteriori diagnostics.
    P = [1+0j]
    for r in ratios:
        P.append(P[-1]*(w+r)/(1+r*w))
    residual = max((abs(P[2*j-1]-P[2*j]-C) for j, C in enumerate(chords, 1)),
                   default=0.0)
    return Fit(ratios, tuple(logs), residual, abs(P[-1]-terminal))


def observe(ratios, w, H, step):
    """Independent forward-rod sum, NOT the differenced chord formula.

    Mark only one even cell per experiment. Require both signed spacings at
    every interface to be positive, including while the mark is applied.
    """
    if not ratios or not all(0 < r < 1 for r in ratios):
        raise ValueError("need at least one cell, with all ratios in (0,1)")
    turns = [1+0j]
    for r in ratios:
        turns.append(turns[-1]*((w+r)/(1+r*w)))
    readings = []
    for mark in range(0, len(ratios)+1, 2):
        a = [(H+step*(j == mark))/(1+r) for j, r in enumerate(ratios, 1)]
        short = [length*r for length, r in zip(a, ratios)]
        if any(x <= v or y <= u for x, y, u, v in zip(a, a[1:], short, short[1:])):
            raise ValueError(f"nonpositive interface spacing with mark {mark}")
        lengths = [-short[0]]+[x-y for x, y in zip(a, short[1:])]+[a[-1]]
        readings.append(complex(fsum(l*p.real for l, p in zip(lengths, turns)),
                                fsum(l*p.imag for l, p in zip(lengths, turns))))
    return readings


def sine_floor(L, U, t):
    return min(2*t*k/(k*k+t*t) for k in (L, U))


def optimal_t(L, U, *, raw=False):
    """Best t for normalized chord errors, or raw marks at exact baseline.

    In the raw case multiply 2/c^2 by |1-w|/step. Below sqrt(L*U)
    the derivative has the sign of 2*y^2+(3-2*U^2)*y-U^2, y=t^2.
    Above sqrt(L*U), both the normalized gain and |1-w| increase.
    """
    if not 1 <= L < U:
        raise ValueError("need a nontrivial interval 1 <= L < U")
    if not raw:
        return sqrt(L*U)
    v = 2*U*U-3
    return sqrt(min(L*U, (v+sqrt(v*v+8*U*U))/4))


def noise_bound(fit, L, U, w, H, step, eta, base_eta=0.0):
    """Log-kappa bound conditional on BOTH chains lying in [L,U].

    eta and base_eta bound the raw complex endpoint errors. We allow a
    nonzero fit residual, and a separately perturbed terminal direction.
    """
    if (not 1 <= L <= U or min(eta, base_eta) < 0 or
            not all(log(L) <= x <= log(U) for x in fit.log_kappa)):
        raise ValueError("check kappa interval and nonnegative error budgets")
    t = abs(1-w)/abs(1+w)
    c = sine_floor(L, U, t)
    d = fit.chord_residual+abs(1-w)*(eta+base_eta)/step
    d_end = fit.terminal_residual+abs(1-w)*base_eta/H
    return 2*asinh(max(d, c*d_end)/(c*c))


def check_inversion():
    assert max(abs(x-0.5) for x in recover(
        3, clock(3), 1, 1/8, [-2/3-1j/3, -3/4-3j/8]).ratios) < 1e-14
    rng = Random(1877)
    worst = 0.0
    count = 0
    for n in (1, 2, 3, 4, 5, 6, 13, 24, 63, 64):
        for t in (0.75, 3, 7, 18):
            w = clock(t)
            for ratios in ((0.5,)*n,
                           tuple(rng.choice((0.1, 0.25, 0.5, 0.875)) for _ in range(n)),
                           tuple(rng.uniform(0.04, 0.9) for _ in range(n))):
                H, step = 2, 1/8
                data = observe(ratios, w, H, step)
                fit = recover(n, w, H, step, data)
                error = max(abs(x-y) for x, y in zip(fit.ratios, ratios))
                worst = max(worst, error)
                assert max(fit.chord_residual, fit.terminal_residual) < 1e-10
                count += 1
    assert worst < 1e-10
    print(f"{count} inversions, largest absolute ratio error {worst:.3g}.")


def check_noise():
    L, U, H, step = 2, 18, 1, 1/16
    rng = Random(1878)
    count = 0
    largest = 0
    for n in (1, 2, 5, 6, 17, 40):
        for t in (2, sqrt(L*U), 18):
            w = clock(t)
            for _ in range(8):
                x = [rng.uniform(log(L)+0.1, log(U)-0.1) for _ in range(n)]
                ratios = [tanh(v/2) for v in x]
                data = observe(ratios, w, H, step)
                for eta, base_eta in ((1e-6, 0), (1e-6, 1e-6)):
                    noisy = [f+rect(eta if j else base_eta, rng.uniform(-pi, pi))
                             for j, f in enumerate(data)]
                    result = recover(n, w, H, step, noisy)
                    error = max(abs(a-b) for a, b in zip(result.log_kappa, x))
                    bound = noise_bound(result, L, U, w, H, step, eta, base_eta)
                    assert error <= bound+1e-11
                    largest = max(largest, error)
                    count += 1
    print(f"{count} noisy fits, max log-kappa error {largest:.3g}; residual bounds passed.")


def paired_test(theta, other, L, U, t):
    """Compare two physically realized strings with identical P_N."""
    w, H, step = clock(t), 1, 1/U
    c = sine_floor(L, U, t)
    samples = []
    for angles in (theta, other):
        kappa = [t/tan(a/2) for a in angles]
        assert all(L <= k <= U for k in kappa)
        ratios = [(k-1)/(k+1) for k in kappa]
        data = observe(ratios, w, H, step)
        fit = recover(len(ratios), w, H, step, data)
        assert max(abs(log(k)-x) for k, x in zip(kappa, fit.log_kappa)) < 1e-10
        samples.append((data, fit))
    (a, f), (b, g) = samples
    assert abs(a[0]-b[0]) < 1e-12
    d = abs(1-w)/step*max(abs((x-a[0])-(y-b[0])) for x, y in zip(a[1:], b[1:]))
    dx = max(abs(u-v) for u, v in zip(f.log_kappa, g.log_kappa))
    assert dx <= 2*asinh(d/(c*c))+1e-10
    return dx/d if d else 0.0


def check_sharpness():
    L, U = 2, 18
    optimum = optimal_t(L, U)
    best = (L+U)**2/(2*L*U)
    rng = Random(1879)
    for t in (2, optimum, 18):
        limit = 2/sine_floor(L, U, t)**2
        assert limit >= best-1e-13
        if t == optimum:
            assert abs(limit-best) < 1e-13
        for n in (5, 6, 9):
            # Large finite changes which merely permute the turns.
            for _ in range(12):
                angles = [2*atan(t/rng.uniform(L, U)) for _ in range(n)]
                paired_test(angles, rng.sample(angles, n), L, U, t)

            # Small changes at fixed terminal point. Move the first four
            # internal prefix angles, not the individual cell turns.
            for margin in (1e-2, 1e-4, 1e-6):
                k = L*exp(margin) if t >= optimum else U*exp(-margin)
                angle = 2*atan(t/k)
                slope = [0, cos(angle), 1, -1, -cos(angle)]+[0]*(n-4)
                h = margin*sin(angle)/16
                delta = [h*(y-x) for x, y in zip(slope, slope[1:])]
                gain = paired_test([angle+d for d in delta], [angle-d for d in delta],
                                   L, U, t)
                assert abs(gain/(2/sin(angle)**2)-1) < 2e-5
            assert abs(gain/limit-1) < 2e-5
        print(f"t={t:g}: finite-difference gain {gain:.7f}, sharp limit {limit:.7f}.")
    for low, high in ((2, 18), (1.2, 1.3)):
        t0 = optimal_t(low, high, raw=True)
        assert (t0 < optimal_t(low, high)) == (high == 1.3)
        for raw in (False, True):
            t0 = optimal_t(low, high, raw=raw)
            def coefficient(t):
                return 2/sine_floor(low, high, t)**2*(abs(1-clock(t)) if raw else 1)
            assert all(coefficient(t0) <= coefficient(t0*exp(i/100))+1e-13
                       for i in range(-200, 201))


def check_rejections():
    for action in (lambda: endpoints(0j), lambda: endpoints(2j),
                   lambda: recover(2, 1+0j, 1, 1/16, [0, 1]),
                   lambda: recover(2, -1+0j, 1, 1/16, [0, 1]),
                   lambda: recover(4, clock(3), 1, 1/16, [0, 1]),
                   lambda: observe((0.9, 0.9), clock(3), 1, 0.2)):
        try:
            action()
        except ValueError:
            continue
        raise AssertionError("expected invalid data or nonpositive gap")


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--demo", action="store_true")
    parser.add_argument("--cells", type=int)
    parser.add_argument("--t", type=Fraction, help="tan(psi/2)")
    parser.add_argument("--H", type=Fraction, default=1, help="common half-perimeter")
    parser.add_argument("--step", type=Fraction, help="single-cell increase")
    parser.add_argument("--readings", nargs=argparse.REMAINDER, metavar="NUMBER",
                        help="last argument: complex endpoints as RE IM pairs")
    args = parser.parse_args()
    if args.demo:
        ratios = [2/3, 1/4, 1/2, 1/4, 7/9]
        H, step, w = 1, 1/16, clock(3)
        data = observe(ratios, w, H, step)
        print("5 cells; t=3, H=1, step=1/16. Endpoint data (real imaginary):")
        for z in data:
            print(z.real, z.imag)
        print(json.dumps(asdict(recover(len(ratios), w, H, step, data)), indent=2))
    elif args.cells is None and args.t is None and args.readings is None and args.step is None:
        if not __debug__:
            parser.error("run tests without -O")
        check_inversion()
        check_noise()
        check_sharpness()
        check_rejections()
    else:
        if None in (args.t, args.step, args.cells) or not args.readings or len(args.readings)%2:
            parser.error("need --cells N --t T --step EPS --readings RE IM ...")
        try:
            coords = [float(Fraction(token)) for token in args.readings]
            data = [complex(x, y) for x, y in zip(coords[::2], coords[1::2])]
            fit = recover(args.cells, clock(float(args.t)), float(args.H), float(args.step), data)
        except (ValueError, OverflowError, ZeroDivisionError) as error:
            parser.error(str(error))
        print(json.dumps(asdict(fit), indent=2))


if __name__ == "__main__":
    main()
