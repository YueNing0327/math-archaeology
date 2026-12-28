"""Exact checks for the two one-bit lamp experiments (standard library only).

    python -B kempe/lamp_gap.py

Every inventory here has N/2 copies of rates 1 and 2. The fixed-time values
are enclosed twice, by Poisson ticks and independently by simplex integration.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, prod

if __package__:
    from . import one_lamp as fixed, random_lamp as alarm
else:
    import one_lamp as fixed, random_lamp as alarm

X, S = Q(1, 2), Q(2)


@lru_cache(None)
def completion(n, twos):
    """CDF of a prefix. Integrate exp(-sum(rate_i*t_i)) over sum(t_i)<=X.

    Expand the exponential before integrating: the degree-j contribution is
    (-1)^j * prod(rates) * X^(n+j) * h_j(rates)/(n+j)!, where h_j is the
    complete homogeneous polynomial. Odd/even truncations enclose it since
    the exponent magnitude is at most 2X = 1.
    """
    h = [1] + [0]*51
    for rate in (1,)*(n-twos) + (2,)*twos:
        for j in range(1, len(h)):
            h[j] += rate*h[j-1]
    terms = [(-1)**j * 2**twos * X**(n+j) * c / factorial(n+j)
             for j, c in enumerate(h)]
    return sum(terms), sum(terms[:-1])


def fixed_reading(word):
    # Odd probability = Pr(S_1<=X) - Pr(S_2<=X) + ... .
    lo = hi = Q(0)
    twos = 0
    for j, rate in enumerate(word, 1):
        twos += (rate == 2)
        a, b = completion(j, twos)
        lo += a if j % 2 else -b
        hi += b if j % 2 else -a
    ticks = fixed.lamp(word, X)
    fixed.cross_check((lo, hi), ticks)
    return ticks


def display(bounds, scale=1):
    """Round both rational endpoints to the same 17 significant digits."""
    lo, hi = (v/scale for v in bounds)
    assert 0 < lo <= hi < 1
    exponent = 0
    while lo < 1:
        lo, hi, exponent = 10*lo, 10*hi, exponent-1
    rounded = round(lo*10**16)
    assert rounded == round(hi*10**16) < 10**17
    digits = str(rounded)
    return f"{digits[0]}.{digits[1:]}E{exponent}"


def check(n):
    words = [tuple(1 + int(i in positions) for i in range(n))
             for positions in combinations(range(n), n//2)]
    words.sort(key=fixed.alternate_key)
    assert len(words) == comb(n, n//2)
    scale = prod(words[0]) * X**(n-1) / factorial(n-1)
    decoder = alarm.Decoder(alarm.exponential(words[0], S))
    readings = []
    for w in words:
        interval = fixed_reading(w)
        q = alarm.exponential(w, S)
        probability = alarm.lamp(q)
        assert probability == alarm.by_events(q)
        assert prod(q) == decoder.P
        readings.append((interval, probability))

    terminal, other, random_gaps = [], [], []
    for i, (w, v) in enumerate(zip(words, words[1:])):
        (a, p), (b, q) = readings[i], readings[i+1]
        gap = fixed.difference(b, a)
        assert gap[0] > 0 and q-p >= decoder.bound > 0
        random_gaps.append(q-p)
        if w[:-2] == v[:-2]:
            terminal.append(gap)
            u, t = alarm.exponential(w[-2:], S)
            assert q-p == decoder.P * abs(1/u - 1/t)
        else:
            other.append(gap)

    # Every terminal transposition has gap |1/a-1/b| * density(S_N,X),
    # independent of prefix order. Bound all of them below every other gap.
    assert len(terminal) == comb(n-2, n//2-1)
    low, high = min(g[0] for g in terminal), max(g[1] for g in terminal)
    assert max(g[0] for g in terminal) <= min(g[1] for g in terminal)
    assert high < min(g[0] for g in other) and high < scale/2
    assert min(random_gaps) == decoder.P == Q(1, 6**(n//2))
    print(n, len(words), display((low, high)), display((low, high), scale),
          min(random_gaps), min(random_gaps)/decoder.P)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    assert fixed.formula(X, 1, 2, 2, 1)[0] > 0
    assert alarm.threshold((1, 2))[1] < S
    print("N words fixed_gap fixed/scale alarm_gap alarm/P")
    for size in (4, 6, 8, 10):
        check(size)
