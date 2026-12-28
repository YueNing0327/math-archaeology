"""Read a permuted unequal-ratio linkage from horizontal residuals (stdlib).

python -B kempe/read_order.py
python -B kempe/read_order.py --ratios 1/3 1/3 17/19 17/19 17/19 5/7 --simulate --omit 2
python -B kempe/read_order.py --ratios 1/4 1/2 2/3 --readings 0.887731 "?" -0.446329 -0.605033

The ratio multiset, positional half-perimeters and L_1=0 are assumed known.
Node indices k=0..N are ordered by the common clock angle psi. '?' is one
missing scalar, not an additional unknown horizontal offset.
"""
import argparse
from fractions import Fraction as Q
from itertools import permutations
import json
from math import cos, fsum, isfinite, sqrt
import sys

if __package__:
    from .unequal_clock import Clock
else:
    from unequal_clock import Clock


def cross(s, t):
    """z_s(-t), including the case s=t."""
    return (s-t)/(1-s*t)


def lengths(n, H, step, profile):
    if profile == "linear":
        return tuple(H+step*(n-j-1) for j in range(n))
    if profile == "geometric":
        return tuple(H+step/(1 << j) for j in range(n))
    raise ValueError("profile must be linear or geometric")


def separation(ratios, step, profile):
    """Rational lower bound for every false half-perimeter test."""
    unique = sorted(set(ratios))
    if len(unique) < 2:
        return None
    n = len(ratios)
    scores = []
    for t in unique:
        closest = min(abs(cross(r, t)) for r in unique if r != t)
        if profile == "linear":
            a = cross(t, unique[0])
            b = cross(unique[-1], t)
            # Every remaining partial product lies in [0, 1+b+...+b^(n-3)]
            # after adding its initial 1; the least multiplier is -a.
            bound = 1-a*(1-b**(n-2))/(1-b)
        else:
            bound = Q(1, 1 << (n-1))
        scores.append(step*closest*bound)
    return min(scores)


def evaluate(ratios, h, start, pos, factors):
    """-(1+t)*f_start(-t)/t, by backward evaluation ending at t=ratios[pos]."""
    t = ratios[pos]
    value = h[pos]
    for j in reversed(range(start, pos)):
        value = h[j]+factors[ratios[j], t]*(value-h[j])
    return value


def align(ratios, h, start, pos, factors):
    """Move one ratio to the front of the current tail, preserving f exactly."""
    for j in reversed(range(start, pos)):
        s, t = ratios[j], ratios[j+1]
        d = (h[j+1]-h[j])*factors[s, t]
        h[j] += d
        h[j+1] += d
        ratios[j], ratios[j+1] = t, s


class OrderProbe:
    """Reuse the same node table for any order of this multiset."""

    def __init__(self, ratios, H=1, step=None, profile="linear"):
        self.ratios = tuple(sorted(map(Q, ratios)))
        self.H = Q(H)
        if not self.ratios or self.H <= 0 or not all(0 < t < 1 for t in self.ratios):
            raise ValueError("need H>0 and at least one ratio in (0,1)")
        if step is None:
            top = self.ratios[-1]
            step = min(self.H/16, 3*self.H*(1-top)/(4*top))
        self.step = Q(step)
        if self.step <= 0:
            raise ValueError("step must be positive")
        self.profile = profile
        self.n = len(self.ratios)
        self.h = lengths(self.n, self.H, self.step, profile)
        self.values = tuple(map(float, self.h))
        if not all(isfinite(x) and x > 0 for x in self.values):
            raise ValueError("use finite positive half-perimeters")
        if any(x <= y for x, y in zip(self.values, self.values[1:])):
            raise ValueError("half-perimeters indistinguishable in binary64")
        bottom, top = self.ratios[0], self.ratios[-1]
        self.span = (1+top)*(1-bottom)/((1-top)*(1+bottom))
        self.positive_gaps = all(y > top*x for x, y in zip(self.h, self.h[1:]))
        self.gap = separation(self.ratios, self.step, profile)
        if self.gap is not None and self.gap <= 0:
            raise ValueError("linear bound inconclusive for this multiset; try --profile geometric")
        self.clock = Clock(self.ratios)
        self.weights = tuple(row.weight for row in self.clock.nodes)
        unique = sorted(set(self.ratios))
        if len(set(self.clock.ratios)) != len(unique):
            raise ValueError("distinct ratios indistinguishable in binary64")
        self.factors = {(s, t): float(cross(s, t)) for s in unique for t in unique}
        self.index = {r: i for i, r in enumerate(self.ratios)}

    def noise_limit(self, omit=None):
        """Sufficient strict per-observation bound in exact arithmetic."""
        if omit is not None and not 0 <= omit <= self.n:
            raise ValueError("missing index outside 0..N")
        if self.gap is None:
            return None  # Only one possible sequence.
        top = self.ratios[-1]
        gain = sqrt(float(2*(1+top)/(1-top)))
        if omit is not None:
            other = fsum(w for i, w in enumerate(self.weights) if i != omit)
            gain *= sqrt(other/self.weights[omit])
        return float(self.gap)/(2*gain)

    def sample(self, order):
        """Independent expansion along cumulative rod angles."""
        order = tuple(map(Q, order))
        if tuple(sorted(order)) != self.ratios:
            raise ValueError("order is not a permutation of the given ratios")
        a = [v/(1+float(t)) for v, t in zip(self.values, order)]
        rods = [-float(order[0])*a[0]]
        rods.extend(x-float(t)*y for x, y, t in zip(a, a[1:], order[1:]))
        rods.append(a[-1])
        out = []
        for row in self.clock.nodes:
            phase = 0.0
            terms = [rods[0]]
            for t, length in zip(order, rods[1:]):
                phase += row.theta[self.index[t]]
                terms.append(length*cos(phase))
            out.append(fsum(terms))
        return out


    def recover(self, readings):
        """Return the greedy order and diagnostics, never a silent tie-break."""
        y = [None if x is None or x == "?" else float(Q(x)) for x in readings]
        if len(y) != self.n+1 or y.count(None) > 1:
            raise ValueError("need N+1 readings, at most one '?' or None")
        if not all(x is None or isfinite(x) for x in y):
            raise ValueError("readings must be finite")
        omit = None
        if None in y:
            omit = y.index(None)
            y[omit] = -fsum(v*w for v, w in zip(y, self.weights) if v is not None)/self.weights[omit]
        # Recover once in the sorted basis. Adjacent exchanges then update
        # the coefficient vector, not the data or the physical machine.
        fit = self.clock.recover(y)
        ratios = list(self.ratios)
        h = [a*(1+float(r)) for r, a in zip(ratios, fit[1:])]
        if not all(isfinite(x) for x in h):
            raise ValueError("rescale the readings")
        margins = []
        for j, target in enumerate(self.values):
            trials = []
            # The undecided tail stays sorted, so take just one copy per value.
            for pos in range(j, self.n):
                if pos > j and ratios[pos] == ratios[pos-1]:
                    continue
                value = evaluate(ratios, h, j, pos, self.factors)
                trials.append((abs(value-target), pos))
            trials.sort()
            if len(trials) > 1:
                margins.append(trials[1][0]-trials[0][0])
                if margins[-1] <= 0:
                    raise ValueError(f"unresolved numerical tie at position {j+1}")
            align(ratios, h, j, trials[0][1], self.factors)
        predicted = self.sample(ratios)
        error = max(abs(a-b) for i, (a, b) in enumerate(zip(y, predicted)) if i != omit)
        limit = self.noise_limit(omit)
        return {
            "order": [str(x) for x in ratios],
            "missing_index": omit, "completed_readings": y,
            "estimated_offset": fit[0],
            "minimum_trial_margin": min(margins, default=None),
            "max_observed_residual": error,
            "strict_noise_limit": limit,
            "residual_below_limit": None if limit is None else error < limit,
        }


def _numerator(order, h):
    # Separate coefficient-level calculation, not sampled clock values.
    if __package__:
        from .unequal import P, ONE, W
    else:
        from unequal import P, ONE, W
    num, den = P(Q(0)), ONE
    for r, length in reversed(list(zip(order, h))):
        num = length*(1-r)*W*den+P(r, 1)*num
        den = P(1, r)*den
    return num, den


def _at(p, t):
    ans = Q(0)
    for x in reversed(p):
        ans = t*ans+x
    return ans


def _exact_checks(probe, orders):
    if __package__:
        from .unequal import linkage
    else:
        from unequal import linkage
    factors = {pair: cross(*pair) for pair in probe.factors}
    flat = [probe.H]*probe.n
    equal = _numerator(probe.ratios, flat)
    assert probe.positive_gaps
    seen, tails = set(), set()
    for order in orders:
        assert _numerator(order, flat) == equal
        num, den = _numerator(order, probe.h)
        assert den == equal[1] and num not in seen
        seen.add(num)
        if len(seen) == 1:
            spec = [(t, v/(1+t)) for t, v in zip(order, probe.h)]
            assert linkage(spec, origin=Q(0))[-1].N == num
        for j in range(probe.n):
            tail = order[j:]
            if tail in tails:
                continue
            tails.add(tail)
            p, q = _numerator(tail, probe.h[j:])
            for t in set(tail):
                value = -(1+t)*_at(p, -t)/(t*_at(q, -t))
                pos = order.index(t, j)
                assert evaluate(order, probe.h, j, pos, factors) == value
                if t == order[j]:
                    assert value == probe.h[j]
                else:
                    assert abs(value-probe.h[j]) >= probe.gap
        # Re-express in the sorted basis and bring each true prefix back.
        ratios = list(order)
        heights = list(probe.h)
        for target in (probe.ratios, order):
            for j, t in enumerate(target):
                align(ratios, heights, j, ratios.index(t, j), factors)
            assert _numerator(ratios, heights) == (num, den)
        assert tuple(heights) == probe.h
    return len(tails)


def verify():
    cases = [
        ("linear", "1/8 2/7 1/2 7/10"),
        ("linear", "2/9 1/3 1/2 3/5 5/7"),
        ("linear", "1/3 1/3 17/19 17/19 17/19 5/7"),
        ("linear", "1/3 1/3 17/19 17/19 17/19 17/19 5/7"),
        ("geometric", "1/11 1/3 1/2 5/7 17/19"),
    ]
    total = exact = trials = 0
    worst = 0.0
    for profile, data in cases:
        probe = OrderProbe(data.split(), profile=profile)
        orders = sorted(set(permutations(probe.ratios)))
        exact += _exact_checks(probe, orders)
        if profile == "linear":
            assert probe.span <= 9
        else:
            assert probe.span > 9
        if probe.n in (6, 7):
            assert probe.span == 9 and probe.gap == probe.step/2**(probe.n-1)
        for order in orders:
            y = probe.sample(order)
            for omit in [None, *range(probe.n+1)]:
                limit = probe.noise_limit(omit)
                for scale in (0, 0.875):
                    data = [None if i == omit else v+(-1)**i*scale*limit
                            for i, v in enumerate(y)]
                    fit = probe.recover(data)
                    assert tuple(map(Q, fit["order"])) == order
                    assert fit["residual_below_limit"]
                    if not scale:
                        worst = max(worst, max(abs(a-b) for a, b in zip(y, fit["completed_readings"])))
                    trials += 1
        total += len(orders)
        print(f"{profile}, N={probe.n}, ratio span={probe.span}, "
              f"{len(orders)} orders, gap >= {probe.gap}")
    same = OrderProbe(["1/3"]*4)
    assert same.recover(same.sample(same.ratios))["order"] == ["1/3"]*4
    print(f"{total} orders; {exact} distinct tails checked exactly by family.")
    print(f"{trials} complete/one-omission trials (clean and perturbed); "
          f"max clean fill error {worst:.3g}.")


def main():
    parser = argparse.ArgumentParser(
        description="Recover an ordering from horizontal readings in common-clock order.",
        epilog="Use no arguments for checks. All brackets concern the ideal fixed-ratio "
               "model with known zero baseline. The numerical limit is not an error "
               "certificate for floating-point arithmetic.")
    parser.add_argument("--ratios", nargs="+", metavar="R",
                        help="known multiset, use fractions or decimals")
    parser.add_argument("--profile", choices=["linear", "geometric"], default="linear")
    parser.add_argument("--base", default="1", help="positive H")
    parser.add_argument("--step", help="positive epsilon (default: H/16 or smaller for slot gaps)")
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--readings", nargs="+", metavar="X",
                        help="N+1 values in increasing psi order, use '?' for one missing value")
    source.add_argument("--simulate", action="store_true",
                        help="generate observations from ratios in the supplied order")
    parser.add_argument("--omit", type=int, metavar="K",
                        help="with --simulate hide clock index K, zero-based 0..N")
    parser.add_argument("--self-test", action="store_true")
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
        parser.error("supply --ratios")
    if args.omit is not None and not args.simulate:
        parser.error("--omit is only for simulated data")
    try:
        probe = OrderProbe(args.ratios, args.base, args.step, args.profile)
        report = {
            "profile": probe.profile, "H": str(probe.H), "epsilon": str(probe.step),
            "half_perimeters": list(map(str, probe.h)),
            "ratio_span": str(probe.span),
            "positive_slot_gaps_guaranteed": probe.positive_gaps,
            "false_test_gap": str(probe.gap) if probe.gap else None,
            "uniform_limit_note": "strict per-observation bound in exact arithmetic; null if all ratios coincide",
            "nodes": [{"k": i, "psi_rad": row.psi, "gap_to_pi_rad": row.gap_to_pi,
                       "weight": row.weight, "noise_limit_if_missing": probe.noise_limit(i)}
                      for i, row in enumerate(probe.clock.nodes)],
            "full_noise_limit": probe.noise_limit(),
        }
        if args.simulate:
            values = probe.sample(args.ratios)
            if args.omit is not None:
                if not 0 <= args.omit <= probe.n:
                    raise ValueError("--omit must be in 0..N")
                values[args.omit] = None
            report["observed"] = values
            report["fit"] = probe.recover(values)
        elif args.readings:
            report["fit"] = probe.recover(args.readings)
        print(json.dumps(report, indent=2, allow_nan=False))
    except (ValueError, OverflowError, ZeroDivisionError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
