"""Finite-radius reversals for odd regular rings; see ring-next-search.md.

Python 3.11+, standard library. Keep the neighboring ring scripts alongside.
  python -B verify_ring_next_search.py             # tables and finite bounds
  python -B -O verify_ring_next_search.py --global # also rerun global windows

All bounds use integers, fractions and outward enclosures. We compare
true fixed-period optimal values via estimates, not a discretized PDE.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from shutil import which

from verify_winding import Interval, PI, ceiling, log_bounds, require, show
from verify_ring import UNIT, chord, costs, product_score
from verify_ring_trials import packed, split
from verify_ring_search import SCALE, accelerated, portable, prepare, rotations, surrogate


def point(x):
    return Interval(Q(x), Q(x))


# Trial words for the screen. Their order and the fact that no other word
# has nearly as small a score must *both* be verified.
TRIALS = {67: ("S3", "P4", "S4", "P5"),
          75: ("S4", "P5"), 83: ("S4", "S5"), 85: ("S4", "S5"),
          87: ("S5", "S4")}


def candidate(k, label):
    h = int(label[1:])
    return packed(k, h) if label[0] == "P" else split(k, h, 2, 1)


def pad(k):
    return {67: 116000, 75: 30000, 87: 30000}.get(k, 1000)


def global_check():
    tasks = {}
    for k, labels in TRIALS.items():
        w, _, _, chords, h = prepare(k)
        runner = candidate(k, labels[1])
        cap = surrogate(runner, w)+2*(k-2)+pad(k)
        tasks[k] = w, cap, runner, chords, h
    if which("pwsh"):
        answers = accelerated(tasks)
    else:
        answers = {k: portable(k, *task[:2]) for k, task in tasks.items()}
    for k, (peak, total, actual) in answers.items():
        expected = set()
        for name in TRIALS[k]:
            expected.update(rotations(candidate(k, name)))
        require(len(expected) == len(TRIALS[k])*k and expected == actual,
                ("survivor mismatch", k))
        print(f"k={k}: peak windows={peak}, total={total}, survivors={len(actual)}")


def cos_value(y):
    # Cosine on [0,2]; after the first two terms, alternating magnitudes
    # decrease. Degree 42 gives a lower bound, degree 44 an upper bound.
    require(0 <= y <= 2, "cosine argument")
    term = value = Q(1)
    for j in range(1, 22):
        term *= -y*y/((2*j-1)*(2*j))
        value += term
    return Interval(value, value-term*y*y/(43*44))


def cos_bounds(x):
    grid = 10**24
    left = Q((grid*x.lo)//1, grid)
    right = Q(ceiling(grid*x.hi), grid)
    a, b = cos_value(right).lo, cos_value(left).hi
    return Interval(Q((a*grid)//1, grid), Q(ceiling(b*grid), grid))


@lru_cache(None)
def projection(k, j):
    # cos(pi*j/k) = 1 - D_j(2k)^2/2.
    if j == 0:
        return point(1)
    h = chord(2*k, j)
    return point(1)-h*h/2


@lru_cache(None)
def ring(k):
    return costs(k)


@dataclass
class Shape:
    k: int
    name: str
    word: str
    f: list
    apos: list
    bpos: list
    score: Interval
    center: Interval  # Q + t/2
    delta: Interval
    ray: list
    tail_minus_core: Interval


@lru_cache(None)
def shape(k, name):
    s = candidate(k, name)
    axis, = [u for u in range(k) if all(s[i] == s[(u-i) % k] for i in range(k))]
    weights, width, chords = ring(k)
    ones = [i for i, c in enumerate(s) if c == "1"]
    zeros = [i for i, c in enumerate(s) if c == "0"]
    raw = [sum(weights[i-j] for j in ones) for i in range(k)]
    f = [Interval(Q(x, UNIT), Q(x+len(ones)*width, UNIT)) for x in raw]
    a = max(ones, key=raw.__getitem__)
    b = min(zeros, key=raw.__getitem__)
    # Reflection makes the indicated ties exact, not merely numerical.
    apos, bpos = [sorted({p, (axis-p) % k}) for p in (a, b)]
    require(all(f[a].lo > f[i].hi for i in ones if i not in apos) and
            all(f[b].hi < f[i].lo for i in zeros if i not in bpos),
            ("nonisolated active orbit", k, name))
    ray = [projection(k, min((2*i-axis) % (2*k), (axis-2*i) % (2*k))) for i in range(k)]
    if ray[a].hi < ray[b].lo:
        ray = [-x for x in ray]
    delta = ray[a]-ray[b]
    require(delta.lo > 0, "active projections do not separate")
    score = f[a]-f[b]
    alt = product_score(s, chords)
    require(alt.lo <= score.hi and score.lo <= alt.hi, "product cross-check")
    center = (log_bounds(k)+f[a]+f[b])/2
    core = max((i for i in ones if i <= axis), key=raw.__getitem__)
    tail = max((i for i in ones if i > axis), key=raw.__getitem__)
    return Shape(k, name, s, f, apos, bpos, score, center, delta, ray, f[tail]-f[core])


def gradient(x, t):
    e0 = t+x.score/2
    mid = x.center-t/2
    require(mid.hi < 0 and mid.lo > -e0.lo, "outer mean")
    return (4*e0/PI)*cos_bounds((-mid)*PI/(2*e0))


@dataclass
class Budget:
    t: Interval
    d: Q
    slope: Q
    tail: Q
    beta: Q
    green: Q
    series: Q
    extra: Q


def budget(k, radius_inverse, extra=Q("-.8")):
    d = Q(1, radius_inverse)
    t = log_bounds(radius_inverse)
    z = t.hi+extra
    c = Q(4, k)
    distances = ring(k)[2][1:]
    inv = sum(1/x.lo for x in distances)
    require(d*d < c/2 and d+d**3 < 1, "collars")
    norm = 4*z/PI.lo
    slope = norm/(1-2*d)
    tail = norm*(d*d/((1-d)*(1-4*d*d)) +
                 d*d*inv/((1-d*d/c)*(1-2*d*d/c)))
    beta = d*slope+tail
    green = d*d*inv/(2*(1-d*d/c)) + k*d*(d+d**3)/(2*(1-d*(d+d**3)))
    series = slope*d**3 + norm*(d+d**3)**2/(1-d-d**3)
    require(Q(3, 2)*(2*t.lo+log_bounds(c/2).lo) > 2*z, "high winding")
    require(Q(5, 2)*t.lo-log_bounds(k).hi/2 > 2*z+beta, "unbalanced periods")
    return Budget(t, d, slope, tail, beta, green, series, extra)


def checks(x, b):
    # Uniform for all smaller d: mixed-color gaps grow in t, whereas
    # d*slope and every error bound decrease.
    require(x.score.hi/2+b.green < b.extra, "budget not feasible")
    a, z = x.apos[0], x.bpos[0]
    g0 = gradient(x, b.t)
    require(g0.lo > 2 and g0.hi < b.slope, 'slope comparison')
    v = b.d*g0.hi
    require(b.t.lo/2+x.center.lo+x.score.lo/2 > 2*v, "mean room")
    for i, f in enumerate(x.f):
        if i not in x.apos:
            gap = x.f[a].lo-f.hi + (0 if x.word[i] == "1" else 2*b.t.lo)
            require(gap > v*max(0, x.ray[a].hi-x.ray[i].lo),
                    ("upper extreme moved", x.name, i))
        if i not in x.bpos:
            gap = f.lo-x.f[z].hi + (0 if x.word[i] == "0" else 2*b.t.lo)
            require(gap > v*max(0, x.ray[i].hi-x.ray[z].lo),
                    ("lower extreme moved", x.name, i))


def errors(x, b):
    # Error in 2(E-t) relative to S-d*D*g0, lower and upper sides.
    low = 2*b.tail+b.d*x.delta.hi*(2*b.beta+4*b.green+2*b.d*b.slope)
    high = 2*(b.green+b.series)+4*b.d*b.d*x.delta.hi*b.slope
    return low, high


def compare(x, y, b):
    ax = gradient(x, b.t)*x.delta
    ay = gradient(y, b.t)*y.delta
    lx, ux = errors(x, b)
    ly, uy = errors(y, b)
    return y.score-x.score-b.d*(ay-ax)+Interval(-ly-ux, uy+lx)


# Dimensions without an entry are checked at the conservative common scale.
WINDOWS = {
    67: ((2000, 2400, 2650, 2750, 2800), 3450),
    75: ((10000, 15000, 18000, 18500, 19000), 20000),
    87: ((10000, 15000, 18000, 19000, 19400, 19600), 20500),
}


def trend(x, y, b):
    return y.score-x.score-b.d*(gradient(y, b.t)*y.delta-gradient(x, b.t)*x.delta)


def verify(k, labels):
    trials = [shape(k, name) for name in labels]
    x, y = trials[:2]
    require(all(a.score.hi < b.score.lo for a, b in zip(trials, trials[1:])),
            "trial order")
    print(f"k={k}: discrete gap {show(y.score-x.score, 14)}")
    if k not in WINDOWS:
        b = budget(k, 100000)
        checks(x, b)
        require(y.score.lo-x.score.hi > 2*(b.beta+b.green),
                "discrete winner not confirmed")
        print("  certified leader for 1/d >= 100000:", x.name)
        return

    knots, last = WINDOWS[k]
    first = budget(k, knots[0])
    for s in trials:
        checks(s, first)
        print(f"  {s.name} active ones {s.apos}, zeros {s.bpos}, "
              f"projected gap {show(s.delta, 7)}")
    require(Q(pad(k), SCALE) > 2*(first.beta+first.green),
            "screened classes may intervene")
    for z in trials[2:]:
        require(z.score.lo-y.score.hi >
                first.d*first.slope*z.delta.hi+2*(first.tail+first.green),
                "third or fourth class may intervene")

    # Each g'=d/dt[g(E0(t),Q(t))] is between 4/pi-1 and 2.
    # Hence Gamma = D_y*g_y - D_x*g_x is increasing and d*Gamma
    # is decreasing in t throughout the window and beyond.
    growth = (4/PI.hi-1)*y.delta.lo-2*x.delta.hi
    gamma = y.delta*gradient(y, first.t)-x.delta*gradient(x, first.t)
    require(growth > 0 and gamma.lo > 2*y.delta.hi, "trend sign")
    for u, v in zip(knots, knots[1:]):
        left, right = budget(k, u), budget(k, v)
        lx, _ = errors(x, left)
        _, uy = errors(y, left)
        upper = trend(x, y, right).hi+lx+uy
        require(upper < 0, ("reversal interval", k, u, v))
    final = budget(k, last)
    lower = compare(x, y, final).lo
    require(lower > 0, ("large-t sign", k))
    for inv in (knots[0], knots[-1], last):
        print(f"  1/d={inv}: 2(E_{y.name}-E_{x.name})",
              show(compare(x, y, budget(k, inv)), 10))
    print(f"  At least one global tie; all ties for 1/d >= {knots[0]} "
          f"are in ({knots[-1]}, {last}).")


def turnover():
    for k, label in ((65, "P4"), (67, "P4"), (73, "P5"), (75, "P5"),
                     (73, "S3"), (75, "S3"), (85, "S4"), (87, "S4")):
        s = shape(k, label)
        gap = s.tail_minus_core
        require(gap.lo > 0 or gap.hi < 0, "unresolved active set")
        print(f"k={k} {label}: peak in alternating tail minus peak in core",
              show(gap, 9))
    for k in WINDOWS:
        x, y = [shape(k, lab) for lab in TRIALS[k][:2]]
        require(y.tail_minus_core.lo > y.score.hi-x.score.lo and
                x.tail_minus_core.hi < 0, "tail causes discrete reversal")
        x_core = x.f[x.apos[0]]
        y_core = y.f[y.apos[0]]-y.tail_minus_core
        require(y_core.hi < x_core.lo, "core peaks alone rank the runner first")


def split_eleven():
    """An exact discrete tie with different convex-hull distances."""
    k = 11
    w, width, chords = ring(k)
    budget0 = budget(k, 1000, Q(1))
    shapes, signatures = [], []
    for s in ("00010101011", "00010110011"):
        ones = [j for j, bit in enumerate(s) if bit == "1"]
        zeros = [j for j, bit in enumerate(s) if bit == "0"]
        vals = [sum(w[i-j] for j in ones) for i in range(k)]
        f = [Interval(Q(x, UNIT), Q(x+width*len(ones), UNIT)) for x in vals]
        a = max(ones, key=vals.__getitem__)
        b = min(zeros, key=vals.__getitem__)
        signatures.append(tuple(tuple(sorted(min(abs(i-j), k-abs(i-j))
                                             for j in ones if j != i)) for i in (a, b)))
        delta = chords[abs(a-b)]
        ray = [(projection(k, 2*min(abs(i-a), k-abs(i-a))) -
                projection(k, 2*min(abs(i-b), k-abs(i-b))))/delta for i in range(k)]
        x = Shape(k, s, s, f, [a], [b], f[a]-f[b], (log_bounds(k)+f[a]+f[b])/2,
                  delta, ray, None)
        checks(x, budget0)
        shapes.append(x)
    x, y = shapes
    require(signatures[0] == signatures[1] and y.delta.lo > x.delta.hi,
            "equal active products, larger projection separation")
    lx, _ = errors(x, budget0)
    _, uy = errors(y, budget0)
    gain = gradient(x, budget0.t).lo*(y.delta.lo-x.delta.hi)-(lx+uy)/budget0.d
    require(gain > 1, "strict first-order splitting")
    print("k=11:", x.apos, x.bpos, "vs", y.apos, y.bpos,
          "2(E_first-E_second) > d for 1/d >= 1000")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--global", dest="rerun", action="store_true",
                        help="rerun both rotation classes and competitor screening")
    args = parser.parse_args()
    if args.rerun:
        global_check()
    else:
        print("Using the finite candidate lists; pass --global to certify the lists.")
    for k, labels in TRIALS.items():
        verify(k, labels)
    turnover()
    split_eleven()
    print("PASS: directed comparisons. No uniqueness or transversality claim for ties.")


if __name__ == "__main__":
    main()
