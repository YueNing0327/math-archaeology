"""Exact total-duration tilts for the alternating shared clocks.

    python -B kempe/tilt.py

Only standard Python and local polynomial helpers from two_level.py.
The checks use rates, not means. Fractions are exact; decimal output is
only for displaying the limiting effective sample fraction.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import zip_longest
from math import prod

if __package__:
    from .two_level import Pair, linear, times, waiting
else:
    from two_level import Pair, linear, times, waiting


def mass(rates, b):
    """E exp(-bT), also the retained fraction for probabilistic thinning."""
    return prod(Q(t, t+b) for t in rates)


def efficiency(rates, b):
    """(E W)^2/E[W^2] for importance weighting, not the thinning rate."""
    value = mass(rates, b)**2/mass(rates, 2*b)
    assert value == prod(Q(t*(t+2*b), (t+b)**2) for t in rates)
    assert 0 < mass(rates, b) <= value <= 1
    return value


@dataclass(frozen=True)
class Gaussian:
    """Exact a + i b for a,b in Q."""
    a: Q
    b: Q = Q(0)

    def __add__(self, z):
        return Gaussian(self.a+z.a, self.b+z.b)

    def __sub__(self, z):
        return Gaussian(self.a-z.a, self.b-z.b)

    def __mul__(self, z):
        return Gaussian(self.a*z.a-self.b*z.b, self.a*z.b+self.b*z.a)

    def __truediv__(self, z):
        p = self*Gaussian(z.a, -z.b)
        norm = z.a*z.a+z.b*z.b
        return Gaussian(p.a/norm, p.b/norm)


ZERO, ONE = Gaussian(Q(0)), Gaussian(Q(1))


def evaluate(poly, s):
    value = ZERO
    for coefficient in reversed(poly):
        value = value*s+Gaussian(Q(coefficient))
    return value


def check_frequency(rates, b, omega):
    """Integrate the original exponential densities with the extra weight.

    E[exp(-bT + i omega sum sigma_i X_i)] =
        prod t_i/(t_i+b-i omega sigma_i). Divide every reading by E W.
    """
    rates, b, omega = tuple(map(Q, rates)), Q(b), Q(omega)
    n = len(rates)
    scale = Gaussian(mass(rates, b))

    def reading(signs):
        raw = prod((Gaussian(t)/Gaussian(t+b, -omega*sign)
                    for t, sign in zip(rates, signs)), start=ONE)
        return raw/scale

    elapsed = [reading([-1]*k+[0]*(n-k)) for k in range(n+1)]
    reflected = [reading([1]*k+[-1]*(n-k)) for k in range(n+1)]
    baseline = elapsed[n]
    assert elapsed[0] == ONE and reflected[0] == baseline

    # Independent shifted prediction using the prefix and phase recursions.
    shifted = tuple(t+b for t in rates)
    P, Z = ONE, ONE
    for j, rate in enumerate(shifted, 1):
        q = Gaussian(Q(0), omega/rate)
        P = P/(ONE+q)
        Z = Z*((ONE+q)/(ONE-q))
        assert elapsed[j] == P
        assert reflected[j] == baseline*Z

    def alternating(values):
        return sum((values[j-1]-values[j] for j in range(n, 0, -2)), ZERO)

    # Cross-check both alternating readings against the old unweighted API.
    D, A, R = waiting(shifted)
    s = Gaussian(Q(0), omega)
    assert baseline == Gaussian(prod(shifted))/evaluate(D, s)
    assert alternating(elapsed) == evaluate(A, s)/evaluate(D, s)
    assert alternating(reflected) == baseline*evaluate(R, s)/evaluate(D, ZERO-s)


def prefix_polynomials(shifted):
    """All-frequency checks by clearing the common denominators.

    Let D_+/-=prod(t_i+b +/- s). After division by the mass, multiply
    elapsed prefixes by D_+, and reflected prefixes by D_- / baseline.
    No division in Q(sqrt(2)) is then needed.
    """
    n = len(shifted)
    D, forward, reflected = waiting(shifted)
    assert D == times(*([t, 1] for t in shifted))
    numerators = []
    for before, after, target in ((0, 1, forward), (1, -1, reflected)):
        prefixes = [times(*([t, before if j < k else after]
                            for j, t in enumerate(shifted))) for k in range(n+1)]
        total = [0]
        for j in range(n, 0, -2):
            total = linear((1, total), (1, prefixes[j-1]), (-1, prefixes[j]))
        # Pair(0) and the integer zero need not compare equal.
        assert all(Pair(0)+x == Pair(0)+y
                   for x, y in zip_longest(total, target, fillvalue=0))
        numerators.append(total)
    return D, *numerators


def check_six():
    """Break the old all-frequency tie. One positive blind frequency remains."""
    e = Pair(6, 6)
    rates = (Pair(2), Pair(18, 12), Pair(2), Pair(18, -12), e, e)
    # Every coefficient of the reflected numerator has b-degree <= 5,
    # because each active difference has a factor -2s and five other factors.
    # Hence six b values certify the polynomial identity for every shift.
    for b in range(6):
        shifted = tuple(t+b for t in rates)
        D, _, R = prefix_polynomials(shifted)
        revD, _, revR = prefix_polynomials(shifted[::-1])
        assert D == revD
        diff = [Pair(0)+x-y for x, y in zip(R, revR)]
        first = 64*b*(b+2)*(e+b)*(e+b)
        third = 64*b*Pair(30+b, 48+3*b)
        expected = [Pair(0)]*7
        expected[1], expected[3] = first, third
        assert diff == expected
        # D(-s) * Delta(C/B) = first*s + third*s^3.
        # At s=i the residual divided by i is first-third.
        assert (first == third) == (b == 0)
        if b == 1:
            assert first-third == Pair(21248, 12864)
        assert first*((b+2)*(b*b+36*b+36)) == D[0]*(64*b)
    print("Six-stage reverse pair: all-frequency tie at b=0;")
    print("  at b=1, omega=1: D(-i) * Delta(C/B) / i = 21248 + 12864 sqrt(2).")


def check_cost():
    # For [1,17], b=1 is sharp across all N, but more than necessary
    # for N=6: the critical span 6+3 sqrt(5) lies between the two trials.
    def span(b):
        return Q(17+b, 1+b)

    assert span(1) == 9
    assert 6 < span(Q(1, 2)) < span(Q(1, 3))
    assert (span(Q(1, 2))-6)**2 < 45 < (span(Q(1, 3))-6)**2
    for n in (6, 32):
        slow = (Q(1),)*n
        mixed = (Q(1), Q(17))*(n//2)
        assert mass(mixed, 1) == Q(17, 36)**(n//2)
        assert mass(mixed, 2) == Q(17, 57)**(n//2)
        assert efficiency(mixed, 1) == Q(323, 432)**(n//2)
        assert efficiency(slow, 1) == Q(3, 4)**n
        for label, rates in (("all slow", slow), ("alternating", mixed)):
            value = efficiency(rates, 1)
            print(f"N={n:2}, b=1, {label:11}: E W={float(mass(rates, 1)):.9g}, "
                  f"eta={float(value):.9g}, 1/eta={float(1/value):.9g}")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O: assertions are the tests.")
    count = 0
    for rates in ((Q(1),), (Q(2), Q(2)),
                  (Q(3, 4), Q(7, 5), Q(2), Q(7, 5), Q(1, 2)),
                  (Q(1), Q(17))*3):
        for b in (Q(0), Q(1, 3), Q(1), Q(7, 2)):
            efficiency(rates, b)
            prefix_polynomials(tuple(t+b for t in rates))
            for k in range(len(rates)+1):
                check_frequency(rates, b, Q(k, 3))
                count += 1
    print(f"{count} exact weighted frequency checks (all prefixes, B, A, C).")
    check_six()
    check_cost()


if __name__ == "__main__":
    main()
