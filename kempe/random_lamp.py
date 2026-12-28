"""One random alarm, one alternating lamp. Exact rational checks.

    python -B kempe/random_lamp.py

A word contains q_i=E exp(-s X_i), not rates. Alarm and stage durations
are independent. The lamp starts dark, toggles at every completion and
keeps its final state. The observable is its population probability, not
the outcome of one Bernoulli trial. Equal q's are indistinguishable.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import isqrt, lcm, prod
from random import Random


def exponential(rates, s):
    """Laplace transforms of exponentials at a rational alarm rate."""
    rates, s = tuple(map(Q, rates)), Q(s)
    if s <= 0 or any(a <= 0 for a in rates):
        raise ValueError("rates must be positive")
    return tuple(a/(a+s) for a in rates)


def lamp(word, tail=0):
    """Compose the affine maps, with optional common continuation."""
    result = Q(tail)
    for q in reversed(word):
        result = q*(1-result)
    return result


def by_events(word):
    """Direct sum over odd counts of completed stages at the alarm."""
    answer, survival = Q(0), Q(1)
    for i, q in enumerate(word):
        if i % 2:
            answer += survival*(1-q)
        survival *= q
    return answer+(survival if len(word) % 2 else 0)


def interval(p, r):
    return p*(1-r)/(1-p*r), r*(1-p)/(1-p*r)


def gap(a, b, p, r):
    """Signed distance from the lower end of branch a to the top of b."""
    return (a*(1-r)-b*(1-p))/(1-p*r)


class Decoder:
    """A known multiset. Both strict separation and boundary contact work."""

    def __init__(self, inventory):
        self.count = Counter(map(Q, inventory))
        if not self.count or not all(0 < q < 1 for q in self.count):
            raise ValueError("need a nonempty list of transforms in (0,1)")
        self.n = self.count.total()
        levels = sorted(self.count)
        p, r = levels[0], levels[-1]
        self.P = prod(q**k for q, k in self.count.items())
        low, high = interval(p, r)
        self.mid = (low+high)/2
        self.branches = {q: (q*(1-high), q*(1-low)) for q in levels}
        self.bound = None
        if p != r:
            g = min(gap(a, b, p, r) for b, a in zip(levels, levels[1:]))
            if g < 0:
                raise ValueError("overlapping branches: this test is inconclusive")
            # F_word(I) has length P*|I| and fixed orientation (-1)^n.
            # Distinct permutations first split after at most n-2 letters.
            self.bound = self.P*(high-low)+p**(self.n-2)*g

    def recover(self, probability, tolerance=0):
        """Nearest surviving branch after adding the common midpoint tail.

        For uniform certified recovery require twice the error budget to be
        less than bound. The final prediction is checked against the input.
        """
        probability, tolerance = Q(probability), Q(tolerance)
        if not 0 <= probability <= 1 or tolerance < 0:
            raise ValueError("invalid probability or error budget")
        if self.bound is not None and 2*tolerance >= self.bound:
            raise ValueError("error budget exceeds the separation guarantee")

        value = probability+(-1)**self.n*self.P*self.mid
        remaining = self.count.copy()
        result = []
        while len(remaining) > 1:
            def distance(q):
                low, high = self.branches[q]
                return max(low-value, value-high, 0)

            choice = min(remaining, key=distance)
            result.append(choice)
            value = 1-value/choice
            remaining[choice] -= 1
            if not remaining[choice]:
                del remaining[choice]
        result.extend(remaining.elements())
        if abs(lamp(result)-probability) > tolerance:
            raise ValueError("no compatible permutation within the error budget")
        return tuple(result)


def quadratics(rates):
    """The signs of these quadratics are the adjacent gap signs for s>0."""
    levels = sorted(set(map(Q, rates)))
    m, M = levels[0], levels[-1]
    for b, a in zip(levels, levels[1:]):
        yield a-b, a*m-b*M, -a*b*(M-m)


def threshold(rates, digits=12):
    """Decimal rational enclosure of the maximum positive root; no floats."""
    scale = 10**digits
    low = high = Q(0)
    for coefficients in quadratics(rates):
        factor = lcm(*(x.denominator for x in coefficients))
        A, B, C = (int(x*factor) for x in coefficients)
        d = B*B-4*A*C
        k = (isqrt(scale*scale*d)-scale*B)//(2*A)
        left = Q(k, scale)
        right = left if (A*left+B)*left+C == 0 else Q(k+1, scale)
        assert (A*left+B)*left+C <= 0 <= (A*right+B)*right+C
        low, high = max(low, left), max(high, right)
    return low, high


def alternating_key(word):
    return tuple(q if i % 2 == 0 else -q for i, q in enumerate(word))


def check_words(levels, max_length):
    """Exhaust all words, grouping permutations by inventory, including ties."""
    count = 0
    for n in range(1, max_length+1):
        groups = defaultdict(list)
        for word in product(levels, repeat=n):
            groups[tuple(sorted(word))].append(word)
        for inventory, words in groups.items():
            decoder = Decoder(inventory)
            previous = None
            for word in sorted(words, key=alternating_key):
                R = by_events(word)
                assert R == lamp(word)
                assert lamp(word, decoder.mid) == R+(-1)**n*decoder.P*decoder.mid
                assert decoder.recover(R) == word
                if previous is not None:
                    assert R-previous >= decoder.bound > 0
                if decoder.bound is not None:
                    noise = decoder.bound*Q(49, 100)
                    for raw in (R-noise, R+noise):
                        if 0 <= raw <= 1:
                            assert decoder.recover(raw, noise) == word
                previous = R
                count += 1
    return count


def check_thresholds():
    assert threshold((1, 4)) == (2, 2)
    lo, hi = threshold((1, 2, 4))
    assert (lo-1)**2 < 13 < (hi-1)**2
    for rates in ((1, 4), (1, 2, 4), (1, 3, 9), (Q(1, 3), 1, Q(7, 4), 5)):
        roots = threshold(rates)
        for s in (Q(1, 2), Q(2), *roots, Q(20)):
            levels = exponential(rates, s)
            p, r = levels[0], levels[-1]
            for (A, B, C), b, a in zip(quadratics(rates), levels, levels[1:]):
                poly = (A*s+B)*s+C
                dist = gap(a, b, p, r)
                assert (poly > 0, poly == 0) == (dist > 0, dist == 0)
    print("Thresholds: {1,4}: 2; {1,2,4}: 1+sqrt(13).")


def check_reversals():
    for rates, s, index in (((1, 4), Q(1), 0),
                            ((1, 4), 2-Q(1, 10**12), 0),
                            ((1, 4), Q(2), 0),
                            ((1, 4), Q(3), 0),
                            ((1, 2, 4), Q(4), 1)):
        levels = exponential(rates, s)
        p, r = levels[0], levels[-1]
        b, a = levels[index:index+2]
        g = gap(a, b, p, r)
        flipped = False
        for k in range(32):
            first = (a,)+(r, p)*k+(b,)
            second = (b,)+(p, r)*k+(a,)
            assert sorted(first) == sorted(second)
            difference = by_events(first)-by_events(second)
            assert difference == g+(p*r)**k*(a-b-g)
            if difference < 0:
                flipped = True
                break
        assert flipped == (g < 0)
        if rates == (1, 4) and s == 1:
            assert k == 2 and difference == Q(-39, 500)
    # A reversed comparison is not itself a collision. These are actual ties.
    for left, right, s, expected in (
            ((4, 4, 1, 1, 1, 1), (1, 1, 4, 1, 1, 4), 1, Q(9, 25)),
            ((3, 9, 1), (1, 3, 9), 3, Q(7, 32))):
        assert sorted(left) == sorted(right) and left != right
        assert s < threshold(left)[0]
        assert by_events(exponential(left, s)) == by_events(exponential(right, s)) == expected
        print(f"Collision at s={s}: {left} and {right}, probability {expected}.")


def check_long():
    n = 2048
    p, r = exponential((1, 4), 2)
    assert p+r == 1
    rng = Random(1877)
    word = [p, r]*(n//2)
    rng.shuffle(word)
    decoder = Decoder(sorted(word))
    R = by_events(word)
    assert R == lamp(word)
    assert decoder.recover(R) == tuple(word)
    noise = decoder.bound*Q(49, 100)
    assert decoder.recover(R+noise, noise) == tuple(word)
    assert decoder.recover(R-noise, noise) == tuple(word)
    # Exact near-coincidence after a common prefix of the slowest letters.
    for s in (2, 3):
        p, r = exponential((1, 4), s)
        prefix = (p,)*(n-2)
        diff = lamp(prefix+(p, r))-lamp(prefix+(r, p))
        assert abs(diff) == p**(n-2)*(r-p)
    print(f"{n} stages at criticality, exact and perturbed decoding passed.")
    print("Long common prefix: final transposition gap = p^(N-2)*(r-p).")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O: assertions are the tests.")
    check_thresholds()
    check_reversals()
    count = sum(check_words(exponential(rates, s), length) for rates, s, length in (
        ((1, 4), 2, 8), ((1, 4), 3, 8), ((1, 2, 4), 5, 5)))
    # Each stage now consists of two iid exponential waits, but the lamp
    # toggles only after the second. The stage law is Erlang, not exponential.
    erlang = tuple(q*q for q in exponential((Q(1, 2), 1, 2), 1))
    assert erlang == (Q(1, 9), Q(1, 4), Q(4, 9))
    erlang_count = check_words(erlang, 5)
    # At s=log 2 a deterministic 2 and a mixture of 1 and 3 are invisible
    # to this alarm: different distributions, identical Laplace samples.
    assert Q(1, 2)**2 == Q(1, 3)*Q(1, 2)+Q(2, 3)*Q(1, 2)**3
    print(f"All permutations by inventory: {count} exponential, {erlang_count} Erlang words.")
    check_long()


if __name__ == "__main__":
    main()
