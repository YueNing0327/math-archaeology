"""Exact local thresholds and a rational noisy decoder; see skew-clock.md.

python -B kempe/skew_clock.py
python -B kempe/skew_clock.py --length 8 --lam 1/2

Standard Python 3.11+. A failed first/last trial is NOT a data collision.
The decoder assumes the multiset is exact and only the marked aggregate
at positive frequencies has additive error. Use Fraction for non-integers.
"""
import argparse
from fractions import Fraction as Q
from itertools import permutations
from math import prod

if __package__:
    from .reflected_wait import Gaussian as C, ONE, ZERO
else:
    from reflected_wait import Gaussian as C, ONE, ZERO


def geometric(p, m):
    return Q(m) if p == 1 else (1-p**m)/(1-p)


def shape(mu, length):
    """Ascending coefficients of the polynomial controlling the minimum."""
    m = length-2
    assert m >= 2 and mu > 0
    return ([-mu]+[2*k-mu*(k+1) for k in range(1, m-1)]
            + [2*(m-1), (m-1)*(1+mu)]
            + [mu*(2*m-1-k) for k in range(m+1, 2*m-1)])


def derivative_test(p, mu, m):
    S = geometric(p, m)
    derivative = (Q(m*(m-1), 2) if p == 1 else
                  (1-m*p**(m-1)+(m-1)*p**m)/(1-p)**2)
    return (mu*S+1)*(S-1)-(1+p)*(mu-p)*derivative


def threshold(length, mu, bits=56):
    """Enclose the sharp *open* finite-length span threshold; None is infinity."""
    mu = Q(mu)
    if length < 1 or mu <= 0:
        raise ValueError("require length >= 1, mu > 0")
    if length <= 3:
        return None
    m = length-2
    lo, hi = Q(0), mu
    while True:
        p = (lo+hi)/2
        sign = derivative_test(p, mu, m)
        if sign == 0:
            lo = hi = p
        elif sign < 0:
            lo = p
        else:
            hi = p
        if lo == 0 or hi == mu:
            continue

        def up(x):
            return (1+x)/(mu-x)

        def down(x):
            return mu+(1+mu)/(geometric(x, m)-1)

        left, right = up(lo)*down(hi), up(hi)*down(lo)
        if (right-left)*(1 << bits) <= 1:
            return left, right


def uniform(mu):
    """Sharp *closed* span for all finite lengths together."""
    mu = Q(mu)
    return (1+2/mu)**2 if mu <= 2 else 2*mu/(mu-1)


def signed_factor(t, u, mu):
    return mu*(u-t)/(u+mu*t)


def trial(order, u, mu):
    """Evaluate the oriented sum at u. For a last trial reverse order first."""
    ans = Q(1)
    for t in reversed(order[:-1]):
        ans = 1+signed_factor(t, u, mu)*ans
    return ans


def gap(order, u, mu):
    """Candidate-dependent false-test separation; nonpositive is inconclusive."""
    distinct = set(order)-{u}
    if not distinct:
        return None
    p = signed_factor(min(order), u, mu)
    q = -signed_factor(max(order), u, mu)
    return min(abs(signed_factor(t, u, mu)) for t in distinct)*(1-q*geometric(p, len(order)-2))


def _factor(s, t, lam, reverse):
    # Forward numerator is lambda*s-t; the reverse trial swaps the factors.
    u, v = s*C(lam)-C(t), s+C(t)
    return (v, u) if reverse else (u, v)


def _prod(seq):
    return prod(seq, start=ONE)


def _denom(rates, s, lam, reverse):
    return _prod(_factor(s, t, lam, reverse)[1] for t in rates)


def _reference(rates, s, lam, reverse):
    """W*(Q-1), evaluated for any chosen order, with no divisions at test sites."""
    W, P = ONE, ZERO
    for k, t in enumerate(reversed(rates)):
        a, b = _factor(s, t, lam, reverse)
        P = a*(W+P) if k else ZERO
        W = b*W
    return P


def observe(rates, s, lam):
    """Direct sum of switched intervals, s imaginary; no prefix-sum shortcut."""
    n = len(rates)
    def node(j):
        den = _prod((C(t)+s if k < j else C(t)-s*C(lam)) for k, t in enumerate(rates))
        return C(prod(rates))/den
    return sum((node(j-1)-node(j) for j in range(n, 0, -2)), ZERO)


def _initial(rates, s, lam, observed):
    den = _denom(rates, s, lam, False)
    other = _denom(rates, s, lam, True)
    baseline = C((-1)**len(rates)*prod(rates))/other
    multiplier = den*C((-1)**(len(rates)+1))/baseline
    return (observed-C(len(rates) % 2)*baseline)*multiplier-other, multiplier


def _interpolate(rates, points, P, errors, lam, reverse, u, reference_values):
    """Return real residual and a provable gain for the raw complex readings."""
    x = C(-u if reverse else u/lam)
    W = _denom(rates, x, lam, reverse)
    result = _reference(rates, x, lam, reverse)/W
    bound = Q(0)
    for i, s in enumerate(points):
        card = _prod((x-z)/(s-z) for z in points if z != s)
        gain = card*x/(s*W)
        result += gain*(P[i]-reference_values[i])
        noise = gain*errors[i]
        bound += abs(noise.real)+abs(noise.imag)
    return result.real, bound


def peel(rates, lam, frequencies, readings, reverse=False):
    """Return the inferred order and a sufficient strict noise radius.

    A radius of None means a constant multiset; zero means no bound was
    certified. The radius is computed along the returned chain. With noise
    strictly below it any compatible true order equals this one by induction.
    Check a forward fit separately to establish that any compatible order exists.
    """
    lam = Q(lam)
    rates = sorted(map(Q, rates))
    if not rates or min(rates) <= 0 or not 0 < lam <= 1:
        raise ValueError("need positive rates and 0 < lambda <= 1")
    mu = 1/lam if reverse else lam
    if (len(readings) != len(frequencies) or len(set(frequencies)) != len(frequencies)
            or any(x <= 0 for x in frequencies) or 2*len(frequencies) < len(rates)-1):
        raise ValueError("supply at least ceil((N-1)/2) distinct positive frequencies")
    points, P, gains = [], [], []
    for omega, value in zip(frequencies, readings):
        s = C(0, omega)
        p, g = _initial(rates, s, lam, value)
        points.extend((s, s.conj()))
        P.extend((p, p.conj()))
        gains.extend((g, g.conj()))
    selected, radii = [], []
    while len(set(rates)) > 1:
        m = len(rates)
        points = points[:m-1]
        refs = [_reference(rates, s, lam, reverse) for s in points]
        tests = []
        for u in sorted(set(rates)):
            val, gain = _interpolate(rates, points, P, gains, lam, reverse, u, refs)
            tests.append((abs(val), u, gain, gap(rates, u, mu)))
        best, first, _, _ = min(tests)
        if sum(v[0] == best for v in tests) > 1:
            raise ValueError('tie in oriented trial values')
        # One common gain bound makes even the unweighted nearest test safe.
        radii.append(max(Q(0), min(row[3] for row in tests))/(2*max(row[2] for row in tests)))
        rates.remove(first)
        selected.append(first)
        for j, s in enumerate(points):
            a, _ = _factor(s, first, lam, reverse)
            P[j] = P[j]/a-_denom(rates, s, lam, reverse)
            gains[j] = gains[j]/a
    selected.extend(rates)
    return tuple(reversed(selected) if reverse else selected), min(radii, default=None)


def check_thresholds():
    for mu in map(Q, ("1/3", "1/2", "1", "3/2", "2", "3")):
        assert threshold(3, mu) is None
        prior = None
        for n in (4, 5, 6, 8, 12):
            poly = shape(mu, n)
            m = n-2
            assert len(poly) == 2*m-1
            nonzero = [x > 0 for x in poly if x]
            assert nonzero == sorted(nonzero) and not nonzero[0] and nonzero[-1]
            for i in range(2*m-1):
                p = mu*Q(i, 2*m-2)
                assert sum(c*p**k for k, c in enumerate(poly)) == derivative_test(p, mu, m)
            lo, hi = threshold(n, mu)
            assert lo > uniform(mu) and (prior is None or hi < prior)
            prior = lo
            # Exact equality construction, not necessarily at the minimizer.
            p = mu/2
            q = 1/geometric(p, m)
            u = mu*(1+p)/(mu-p)
            top = u*(mu+q)/(mu*(1-q))
            order = [Q(1), top]+[Q(1)]*(n-3)+[u]
            assert signed_factor(1, u, mu) == p and signed_factor(top, u, mu) == -q
            assert trial(order, u, mu) == trial(order, order[0], mu) == 1
            assert top >= lo
    print("30 finite minima: derivative coefficients, root brackets and false trials verified.")


def check_local_failures():
    lam = Q(1, 2)
    for rates, reverse in [((2, 65, 2, 5), False), ((2, 1, 8, 1), True)]:
        ordered = rates[::-1] if reverse else rates
        mu = 1/lam if reverse else lam
        assert trial(ordered, ordered[0], mu) == trial(ordered, ordered[-1], mu) == 1
        # A single positive real argument separates all full rational functions.
        values = {_reference(perm, C(1), lam, False) for perm in permutations(rates)}
        assert len(values) == len(set(permutations(rates))) == 12
        print(f"{rates}: false {'last' if reverse else 'first'} candidate {ordered[-1]}, "
              "but all 12 full functions differ.")


def check_conventions(order):
    s = C(0, Q(2, 3))
    p = [C(t)/(C(t)+s) for t in order]
    q = [x.conj() for x in p]
    old_A, old_C = ZERO, ZERO
    for i in range(len(order)-1, -1, -2):
        old_A += _prod(p[:i])*(ONE-p[i])
        old_C += _prod(q[:i])*(p[i]-q[i])*_prod(p[i+1:])
    assert observe(order, s, 0) == old_A
    assert observe(order, s, 1) == old_C.conj()


def check_decode():
    count = 0
    least = None
    for lam, n in [(Q(1, 3), 4), (Q(1, 2), 5), (Q(3, 4), 6), (Q(1), 7)]:
        # Include repeats, and an odd number of interpolation nodes.
        rates = tuple(Q(1+j % 3) for j in range(n))
        freqs = [Q(1+j, 2) for j in range(n//2)]
        for order in (rates, rates[::-1], tuple(sorted(rates))):
            check_conventions(order)
            clean = [observe(order, C(0, w), lam) for w in freqs]
            for reverse in (False, True):
                goal = order[::-1] if reverse else order
                mu = 1/lam if reverse else lam
                for w, y in zip(freqs, clean):
                    P, _ = _initial(rates, C(0, w), lam, y)
                    assert P == _reference(goal, C(0, w), lam, reverse)
                for j in range(n-1):
                    tail = goal[j:]
                    for r in set(tail):
                        tested = trial(tail, r, mu)-1
                        if r == tail[0]:
                            assert not tested
                        else:
                            assert abs(tested) >= gap(tail, r, mu) > 0
                result, radius = peel(rates, lam, freqs, clean, reverse)
                assert result == order and radius > 0
                least = radius if least is None else min(least, radius)
                # At every positive frequency perturb both coordinates.
                noise = C(3*radius/10, 2*radius/5)
                assert noise.norm2() == radius*radius/4
                noisy = [x+(noise if i % 2 else -noise) for i, x in enumerate(clean)]
                assert peel(rates, lam, freqs, noisy, reverse) == (order, radius)
                count += 2
    print(f"{count} exact and perturbed decodings; smallest radius {float(least):.6g}.")


def worked_example():
    rates = [1, 1, 2, 2, 3]
    order = (1, 2, 3, 1, 2)
    lam, freqs = Q(1, 2), [Q(1, 2), Q(1)]
    samples = [C(Q(926187264, 6550799125), Q(5231518848, 6550799125)),
               C(Q(-1809, 7225), Q(3717, 7225))]
    assert samples == [observe(order, C(0, w), lam) for w in freqs]
    assert peel(rates, lam, freqs, samples) == (order, Q(1179648, 195552875))
    assert peel(rates, lam, freqs, samples, True) == (order, Q(882, 684833))
    print(f"Two-frequency example: order {order}, both noise radii verified.")


def report(n, lam):
    if n < 1 or not 0 < lam <= 1:
        raise ValueError("require N>=1 and 0 < lambda <= 1")
    print(f"N={n}, lambda={lam}")
    for name, mu in (("first", lam), ("last", 1/lam)):
        interval = threshold(n, mu)
        limit = uniform(mu)
        if interval is None:
            print(f"  {name}: all spans; all lengths simultaneously <= {limit}")
            continue
        # Rational outward rounding; brackets enclose the threshold, not
        # an allowed closed interval for the span.
        scale = 10**10
        lo, hi = interval
        fmt = lambda x: f"{x//scale}.{x%scale:010d}"
        print(f"  {name}: open threshold in [{fmt(int(lo*scale))}, "
              f"{fmt(-int((-hi*scale)//1))}], all lengths simultaneously <= {limit}")


def _fraction(value):
    try:
        return Q(value)
    except (ValueError, ZeroDivisionError):
        raise argparse.ArgumentTypeError("expected a rational value") from None


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Sharp single-step span thresholds, not collisions.")
    parser.add_argument("--length", type=int, default=None, help="number of stations")
    parser.add_argument("--lam", type=_fraction, default=Q(1, 2), help="skew factor in (0,1], e.g. 1/3")
    args = parser.parse_args()
    if args.length is None:
        if not __debug__:
            parser.error("run checks without -O")
        check_thresholds()
        check_local_failures()
        check_decode()
        worked_example()
    try:
        targets = (4, 6, 8, 12) if args.length is None else (args.length,)
        for length in targets:
            report(length, args.lam)
    except ValueError as err:
        parser.error(str(err))
