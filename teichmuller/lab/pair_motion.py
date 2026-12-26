"""Numerical comparison for two ordered interior landmarks in a fixed disk.

    python -B pair_motion.py                         # six check cases
    python -B pair_motion.py .25 0 -.25 0 -.20 .10 .35 .15

Complex arguments for the importable estimate / compare functions. JSON
coordinates are [real, imaginary]. Python 3.10+, no packages or network.

lower = max(width ratio, single-point costs, both truncated trace tests).
probe_lower = lower strengthened by separate harmonic tests in both directions.
upper_sample = least sampled worst distortion of the tested cylinder maps.
The forward/reverse entries always retain raw diagnostics. For identity and
swap, top-level endpoints use the known formula, not a numerical discrepancy.
Change --modes and --probe-modes separately to test truncation sensitivity.

The *formulas* use integrals and a continuous supremum. This implementation
uses floating point quadrature and a sampled maximum. Neither endpoint of
the reported interval is a certified enclosure; grid doubling is diagnostic.
"""

import argparse
import cmath
from dataclasses import dataclass
import json
import math
import operator
import sys

TAU = 2*math.pi
CASES = {
    "swap": (.25, -.25, -.25, .25),
    "identity": (.25, -.25, .25, -.25),
    "stretch": (.25, -.25, .50, -.50),
    "quarter_turn": (.25, -.25, .25j, -.25j),
    "off_axis_near_swap": (.25, -.25, -.20+.10j, .35+.15j),
    "different_centers": (.10+.40j, -.35-.15j, .45+.05j, -.25-.35j),
}
DISCLAIMER = (
    "Floating-point prototype, NOT a certificate: integrals are approximate "
    "and the maximum on a finite grid can miss the continuous supremum. "
    "Grid doubling checks resolution, not optimality or mathematical rigor."
)


def xy(z):
    return [z.real, z.imag]


def agm(y):
    if not (0 < y <= 1):
        raise ValueError("AGM argument out of range; geometry exceeds precision")
    x = 1.
    for _ in range(32):
        x, y = (x+y)/2, math.sqrt(x*y)
        if abs(x-y) <= 2*math.ulp(x):
            return (x+y)/2
    raise ValueError("AGM not resolved at this precision")


def separation(p, q):
    """Pseudohyperbolic separation, and its complement without subtraction."""
    den = abs(1 - q.conjugate()*p)
    r = abs(p-q)/den
    complement = math.sqrt((1-abs(p))*(1+abs(p))*(1-abs(q))*(1+abs(q)))/den
    return min(r, 1.), min(complement, 1.)


def single_point(p, q):
    """Teichmüller's one-point displacement formula with identity boundary."""
    if p == q:
        return 1.
    r, complement = separation(p, q)
    mu = math.pi*agm(complement)/(2*agm(r))
    return 1/math.tanh(mu/2)**2


@dataclass(frozen=True)
class Mobius:
    """z -> rotation * (z - center)/(1 - conj(center)*z)."""
    center: complex
    rotation: complex

    def __call__(self, z):
        return self.rotation*(z-self.center)/(1-self.center.conjugate()*z)

    def inverse(self, z):
        w = z*self.rotation.conjugate()
        return (w+self.center)/(1+self.center.conjugate()*w)

    def after_inverse(self, source):
        """self after source^{-1}, determined by its zero and value at 1."""
        center = source(self.center)
        unit = self(source.inverse(1))*(1-center.conjugate())/(1-center)
        if abs(center) >= 1 or abs(unit) < 1e-12:
            raise ValueError("boundary transformation exceeds precision")
        return Mobius(center, unit/abs(unit))

    def boundary_speed(self, z):
        r = abs(self.center)
        return (1-r)*(1+r)/abs(z-self.center)**2

    def info(self):
        return {"center": xy(self.center), "rotation": xy(self.rotation)}


class Frame:
    """Normalize the first point to +radius and the second to -radius."""
    def __init__(self, first, second):
        r, complement = separation(first, second)
        a = r/(1+complement)
        if not 0 < a < 1:
            raise ValueError("indistinguishable points or separation beyond precision")
        raw = (first-second)/(1-second.conjugate()*first)
        rotation = raw.conjugate()/abs(raw)
        center = Mobius(second, rotation).inverse(a)
        unit = (rotation+a*second.conjugate())/(1+a*rotation*second)
        mapping = Mobius(center, unit/abs(unit))
        error = max(abs(mapping(first)-a), abs(mapping(second)+a))
        if error > 2e-10*a or abs(center) >= 1:
            raise ValueError("point pair is ill-conditioned at floating precision")
        self.mapping = mapping
        self.normalization_error = error
        self.radius = a
        self.rate_factor = agm(math.sqrt((1-a*a)*(1+a*a)))
        self.width = math.pi*self.rate_factor/(4*agm(a*a))

    def rate(self, sin_phi):
        """Derivative of the end-circle coordinate t_a(phi)."""
        a = self.radius
        return self.rate_factor/math.hypot(1-a*a, 2*a*sin_phi)

    def angle(self, phi, n):
        """Integral from zero, with exact quadrant increments."""
        quadrant = math.pi/2
        k = round(phi/quadrant)
        offset = k*quadrant
        step = (phi-offset)/n
        if step == 0:
            return offset
        return offset + step/3*math.fsum(
            (1 if i in (0, n) else 2 if i % 2 == 0 else 4)
            * self.rate(math.sin(offset+i*step)) for i in range(n+1))

    def info(self):
        return {"radius": self.radius, "half_width": self.width,
                "mapping": self.mapping.info(), "normalization_error": self.normalization_error}


def prefix_angles(rates):
    """Composite Simpson integration with a midpoint per grid interval."""
    grid = len(rates)//2
    step = TAU/grid
    angles = []
    total = carry = 0.
    for i in range(0, 2*grid, 2):
        angles.append(total)
        addition = step*(rates[i]+4*rates[i+1]+rates[i+2])/6 - carry
        new = total + addition
        carry = (new-total)-addition
        total = new
    error = abs(total-TAU)
    if error > 1e-8 or max(rates)*step > .35:
        raise ValueError("end angles underresolved; increase --grid")
    return angles, error


def dilatation(excess):
    """Larger root for K + 1/K = 2 + excess, stable near one."""
    return 1 + (excess + math.sqrt(excess*(excess+4)))/2


def boundary_data(source, target, grid, modes, probe_modes):
    """t_a(phi), lifted h(t_a(phi)), h' and quadrature weights in dt/(2*pi).

    Integrate the analytic angular speeds rather than unwrapping a sequence
    of principal arguments. Use the same source angle phi at each sample.
    """
    g = target.mapping.after_inverse(source.mapping)
    h0 = target.angle(cmath.phase(g(1)), grid)
    source_rates, target_rates = [], []
    for i in range(2*grid+1):
        z = cmath.rect(1., math.pi*i/grid)
        source_rates.append(source.rate(z.imag))
        target_rates.append(target.rate(g(z).imag)*g.boundary_speed(z))
    if max(modes*max(source_rates), probe_modes*max(target_rates))*TAU/grid > math.pi/2:
        raise ValueError("Fourier modes underresolved; increase --grid or reduce --modes")
    t, t_error = prefix_angles(source_rates)
    y, y_error = prefix_angles(target_rates)
    delta = [h0 + v-u for u, v in zip(t, y)]
    weights = source_rates[:-1:2]
    norm = math.fsum(weights)
    weights = [w/norm for w in weights]
    speeds = [target_rates[2*i]/source_rates[2*i] for i in range(grid)]
    mean = math.fsum(d*w for d, w in zip(delta, weights))
    principal = math.remainder(mean, TAU)
    delta = [d-mean+principal for d in delta]
    return (t, delta, speeds, weights, principal,
            {"boundary_mobius": g.info(), "angle_closure_error": max(t_error, y_error),
             "angle_speed_min": min(speeds), "angle_speed_max": max(speeds)})


def dot(x, y):
    return math.fsum(map(operator.mul, x, y))


def rayleigh_test(matrix):
    """Approximate a leading eigenvector, then evaluate its actual quotient."""
    n = len(matrix)
    a = [row[:] for row in matrix]
    v = [[float(i == j) for j in range(n)] for i in range(n)]
    for _ in range(20):
        active = False
        for p in range(n-1):
            for q in range(p+1, n):
                off = a[p][q]
                if abs(off) < 2e-15:
                    continue
                active = True
                tau = (a[q][q]-a[p][p])/(2*off)
                tangent = math.copysign(1, tau)/(abs(tau)+math.hypot(1, tau))
                cosine = 1/math.hypot(1, tangent)
                sine = tangent*cosine
                a[p][p] -= tangent*off
                a[q][q] += tangent*off
                a[p][q] = a[q][p] = 0.
                for i in range(n):
                    if i not in (p, q):
                        x, y = a[i][p], a[i][q]
                        a[i][p] = a[p][i] = cosine*x-sine*y
                        a[i][q] = a[q][i] = sine*x+cosine*y
                    x, y = v[i][p], v[i][q]
                    v[i][p], v[i][q] = cosine*x-sine*y, sine*x+cosine*y
        if not active:
            break
    column = max(range(n), key=lambda j: a[j][j])
    vector = [row[column] for row in v]
    product = [dot(row, vector) for row in matrix]
    value = dot(vector, product)/dot(vector, vector)
    residual = math.sqrt(math.fsum((x-value*y)**2 for x, y in zip(product, vector)))
    return value, vector, residual


def mode_energies(n, width):
    """Dirichlet integrals divided by 4*pi, for odd-under-deck harmonics."""
    result = []
    for j in range(1, n+1):
        factor = math.tanh(j*width)
        result.extend([j/(2*factor), j*factor/2])
    return result


def harmonic_probes(L, B, d, delta, t, weights, fourier, probe_modes, correction):
    """Additional numerical Dirichlet test, separate from the trace formula.

    Trial functions on the target cylinder are linear combinations of
    X,Y and of cos(jY)*sinh(jX)/sinh(jB), sin(jY)*cosh(jX)/cosh(jB).
    Their derivatives are single-valued; they change sign under the deck
    involution. For each lift, compare the least source energy for the given
    traces to the target energy. Source harmonics omitted are nonnegative.
    """
    m = B/L
    target_energy = [B, B] + mode_energies(probe_modes, B)
    source_energy = [1/L, L] + mode_energies(len(fourier), L)
    boundary = [u+z for u, z in zip(t, delta)]
    traces = []
    for j in range(1, probe_modes+1):
        for trig in (math.cos, math.sin):
            traces.append([trig(j*y) for y in boundary])
    # Rows are right-trace constant, linear slope, cos 1, sin 1, ...
    proj = [[B, d] + [dot(weights, row) for row in traces],
            [0., 1.] + [0.]*len(traces)]
    for j, cosine, sine, _ in fourier:
        for factor, trig in ((cosine, math.cos), (sine, math.sin)):
            term = [2*w*trig(j*u) for w, u in zip(weights, t)]
            proj.append([0., factor] + [dot(term, row) for row in traces])
    classes = []
    for k in (-1, 0, 1):
        mean = d+TAU*k
        proj[0][1] = mean
        columns = [[x*math.sqrt(w/target_energy[i]) for w, x in zip(source_energy, col)]
                   for i, col in enumerate(zip(*proj))]
        gram = [[dot(col1, col2) for col2 in columns] for col1 in columns]
        value, vector, residual = rayleigh_test(gram)
        coeffs = [x/math.sqrt(w) for x, w in zip(vector, target_energy)]
        trace = dilatation(((m-1)**2+(mean/L)**2+correction)/m)
        classes.append({"extra_turns": k, "rayleigh": value, "trace_lower": trace,
                        "residual_norm": residual, "test_coefficients": coeffs,
                        "combined_lower": max(trace, value)})
    # For ALL remaining lifts |d+2*pi*k| >= 4*pi-|d|. Never use only a
    # convenient lift as if it were known to be the minimizing class.
    outside = dilatation(((m-1)**2+((2*TAU-abs(d))/L)**2+correction)/m)
    return {"target_modes": probe_modes, "source_modes": len(fourier),
            "classes": classes, "other_classes_trace_floor": outside,
            "probe_lower": min(outside, *(c["combined_lower"] for c in classes))}


def direction(source, target, grid, modes, probe_modes):
    """Lift to a cylinder. A trace lower bound and linear interpolation test."""
    L, B = source.width, target.width
    m = B/L
    t, delta, speeds, weights, d, info = boundary_data(source, target, grid, modes, probe_modes)
    # The right end trace is t+delta(t); the left is t-delta(-t).
    # cosines extend by sinh(js)/sinh(jL), sines by cosh(js)/cosh(jL).
    fourier = []
    weighted = [2*(z-d)*w for z, w in zip(delta, weights)]
    for j in range(1, modes+1):
        c = math.fsum(w*math.cos(j*u) for w, u in zip(weighted, t))
        s = math.fsum(w*math.sin(j*u) for w, u in zip(weighted, t))
        tanh = math.tanh(j*L)
        energy = j*(c*c/tanh + s*s*tanh)/(2*L)
        fourier.append([j, c, s, energy])
    correction = math.fsum(row[3] for row in fourier)
    excess = ((m-1)**2 + (d/L)**2)/m
    basic = dilatation(excess)
    trace = dilatation(excess+correction/m)
    # At fixed t, the Jacobian is m*h'_interpolated. The expression
    # for K+1/K is convex in this positive speed, so test the two ends.
    # Both ends have the same supremum by reflection. In a uniform phi grid
    # t_a(-phi)=-t_a(phi), so the reflected index is exactly -i mod grid.
    # For an increasing lifted h, |delta-d| <= pi by integration. No shift
    # outside {-1,0,1} can improve this interpolation over the principal one.
    shear = [(u+delta[-i])/(2*L) for i, u in enumerate(delta)]
    candidates = []
    for k in (-1, 0, 1):
        shift = TAU*k/L
        worst, index = max((((m-speed)**2 + (slope+shift)**2)/(m*speed), i)
                           for i, (slope, speed) in enumerate(zip(shear, speeds)))
        candidates.append({"extra_turns": k, "upper_sample": dilatation(worst),
                           "worst_phi": TAU*index/grid})
    winning = min(candidates, key=lambda entry: entry["upper_sample"])
    if probe_modes:
        info["probe"] = harmonic_probes(L, B, d, delta, t, weights, fourier,
                                        probe_modes, correction)
    return dict(info, width_ratio=m, principal_mean=d, mean_only_lower=basic,
                angular_energy=correction, trace_lower=trace,
                coefficients_j_cos_sin_energy=fourier, interpolants=candidates,
                upper_sample=winning["upper_sample"], best_extra_turns=winning["extra_turns"])


def estimate(p1, p2, q1, q2, grid=4096, modes=24, probe_modes=4):
    """Evaluate one resolution. All four points are complex disk coordinates."""
    if not isinstance(grid, int) or grid < 64 or grid % 2:
        raise ValueError("grid must be an even integer >=64")
    if not isinstance(modes, int) or not 1 <= modes <= grid//4:
        raise ValueError("modes must be an integer from 1 to grid/4")
    if not isinstance(probe_modes, int) or not 0 <= probe_modes <= 12:
        raise ValueError("probe_modes must be an integer from 0 to 12")
    probe_modes = min(probe_modes, modes)
    points = tuple(complex(z) for z in (p1, p2, q1, q2))
    if not all(abs(z) < 1 for z in points):
        raise ValueError("coordinates must be finite and strictly inside the unit disk")
    p1, p2, q1, q2 = points
    if p1 == p2 or q1 == q2:
        raise ValueError("the two points in each ordered pair must be distinct")
    source, target = Frame(p1, p2), Frame(q1, q2)
    forward = direction(source, target, grid, modes, probe_modes)
    reverse = direction(target, source, grid, modes, probe_modes)
    singles = [single_point(p1, q1), single_point(p2, q2)]
    width_only = max(source.width/target.width, target.width/source.width)
    lower = max(width_only, *singles, forward["trace_lower"], reverse["trace_lower"])
    probe_lower = (max(lower, forward["probe"]["probe_lower"], reverse["probe"]["probe_lower"])
                   if probe_modes else lower)
    upper = min(forward["upper_sample"], reverse["upper_sample"])
    if not (math.isfinite(upper) and math.isfinite(probe_lower)) or probe_lower > upper*(1+1e-8):
        raise ArithmeticError("inconsistent sampled bounds; increase --grid")
    check = None
    if (p1, p2) in ((q1, q2), (q2, q1)):
        identity = p1 == q1
        exact = 1. if identity else math.exp(2*math.asinh(math.pi/(2*source.width)))
        check = {"case": "identity" if identity else "swap",
                 "formula_value": exact, "raw_lower": lower, "raw_probe_lower": probe_lower,
                 "raw_upper_sample": upper, "max_abs_error":
                 max(abs(x-exact) for x in (lower, probe_lower, upper))}
        lower = probe_lower = upper = exact
    return {"grid": grid, "modes": modes, "p1_p2_q1_q2": [xy(z) for z in points],
            "source": source.info(), "target": target.info(),
            "width_only": width_only, "single_point": singles,
            "forward": forward, "reverse": reverse, "lower": lower,
            "probe_lower": probe_lower, "upper_sample": upper,
            "closed_form_check": check, "certified": False}


def compare(p1, p2, q1, q2, grid=4096, modes=24, probe_modes=4):
    """Grid-doubling check at fixed Fourier truncation."""
    if not isinstance(grid, int) or grid < 128 or grid % 4:
        raise ValueError("comparison grid must be divisible by four and >=128")
    args = p1, p2, q1, q2
    result = estimate(*args, grid=grid, modes=modes, probe_modes=probe_modes)
    coarse = estimate(*args, grid=grid//2, modes=modes, probe_modes=probe_modes)
    keys = ("grid", "modes", "lower", "probe_lower", "upper_sample")
    result["coarse"] = {k: coarse[k] for k in keys}
    result["grid_change_abs"] = {
        k: abs(result[k]-coarse[k]) for k in ("lower", "probe_lower", "upper_sample")}
    for name in ("forward", "reverse"):
        result["grid_change_abs"][name+"_trace"] = abs(
            result[name]["trace_lower"]-coarse[name]["trace_lower"])
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("coords", metavar="coordinate", nargs="*", type=float,
                        help="p1x p1y p2x p2y q1x q1y q2x q2y (or none for examples)")
    parser.add_argument("--grid", type=int, default=4096)
    parser.add_argument("--modes", type=int, default=24)
    parser.add_argument("--probe-modes", type=int, default=4,
                        help="extra target harmonics (0 disables, maximum 12)")
    args = parser.parse_args()
    if len(args.coords) not in (0, 8):
        parser.error("supply exactly eight coordinates, or none to run all examples")
    cases = CASES
    if args.coords:
        cases = {"custom": [complex(x, y) for x, y in zip(args.coords[::2], args.coords[1::2])]}
    try:
        results = {key: compare(*points, grid=args.grid, modes=args.modes, probe_modes=args.probe_modes)
                   for key, points in cases.items()}
        print(json.dumps({"notice": DISCLAIMER, "cases": results}, allow_nan=False, indent=2))
    except (ArithmeticError, ValueError) as exc:
        print(json.dumps({"error": str(exc), "certified": False}), file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
