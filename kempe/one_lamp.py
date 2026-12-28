"""One-lamp order and collision certificates (standard library only).

Run: python -B kempe/one_lamp.py
Rates used in these examples are positive integers. All times, probability
bounds, sign decisions and root brackets are rational, not binary floats.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import factorial


ORDER = 80
GRID = 10**12


@lru_cache(maxsize=256)
def weights(time, rate):
    """Weights for uniformization after multiplying by q^ORDER ORDER!."""
    p, q = time.numerator, time.denominator
    d = ORDER
    assert 0 < p*rate < (d+2)*q
    coefficients = [q**d*factorial(d)]
    for k in range(1, d+1):
        coefficients.append(coefficients[-1]*p//(q*k))
    total = sum(c*rate**k for k, c in enumerate(coefficients))
    # The omitted exp(rate*time) terms have successive ratio <= rate*time/(d+2).
    divisor = (d+1)*((d+2)*q-rate*p)
    tail = ((rate*p)**(d+1)*(d+2)+divisor-1)//divisor
    return coefficients, total+tail, tail


@lru_cache(maxsize=1024)
def ticks(word, cycle):
    """Odd mass after k ticks, scaled by rate**k. Repeat the last two or stop."""
    n, rate = len(word), max(word)
    assert min(word) > 0 and (not cycle or n >= 2)
    states = [1]+[0]*n
    values = []
    for _ in range(ORDER+1):
        values.append(sum(states[1::2]))
        states[n] *= rate
        for j in range(n-1, -1, -1):
            states[j+1] += states[j]*word[j]
            states[j] *= rate-word[j]
        if cycle:
            states[n-2] += states[n]
            states[n] = 0
    return values


def lamp(word, time, cycle=False):
    coefficients, denominator, error = weights(time, max(word))
    odd = sum(c*v for c, v in zip(coefficients, ticks(word, cycle)))
    # The missing numerator is between zero and the actual missing denominator.
    return F(odd, denominator), F(odd+error, denominator)


def difference(x, y):
    return x[0]-y[1], x[1]-y[0]


def direction(bounds):
    lo, hi = bounds
    assert lo > 0 or hi < 0, "interval too wide to certify the sign"
    return 1 if lo > 0 else -1


def decimal(ticks):
    return f"{ticks//GRID}.{ticks%GRID:012d}"


def crossing(gap, left, right):
    """Find a strict sign bracket; no global monotonicity assumed."""
    def sign(j):
        return direction(gap(F(j, GRID)))
    assert sign(left) == 1 and sign(right) == -1
    while right-left > 1:
        mid = (left+right)//2
        if sign(mid) > 0:
            left = mid
        else:
            right = mid
    print(f"({decimal(left)}, {decimal(right)})")
    return left, right


def exponential_sum(time, terms):
    """Independent Taylor bounds for sums of c exp(-r*time), with r >= 0."""
    center, error = F(0), F(0)
    for c, r in terms:
        series = F(1)
        for k in range(ORDER, 0, -1):
            series = 1-series*(r*time)/k
        center += c*series
        error += abs(c)*(r*time)**(ORDER+1)/factorial(ORDER+1)
    return center-error, center+error


def cross_check(first, second):
    lower, upper = max(first[0], second[0]), min(first[1], second[1])
    assert lower <= upper
    assert direction(first) == direction(second)


def formula(time, m, L, a, b):
    K = m+L
    ca, cb = F(a-m, K-a), F(L-b, K-b)
    return exponential_sum(time, [(F(m-L, K), 0), (ca, a), (cb, b),
                                  (F(L-m, K)-ca-cb, K)])


def thresholds(rates):
    m, L = rates[0], rates[-1]
    critical = []
    for b, a in zip(rates, rates[1:]):
        low, high = (a, L, m), (b, m, L)
        print(f"{rates}, first {a} vs {b}, threshold:", end=" ")
        bounds = crossing(lambda t: difference(lamp(low, t, True), lamp(high, t, True)),
                          GRID//10, GRID)
        for j in bounds:
            t = F(j, GRID)
            cross_check(difference(lamp(low, t, True), lamp(high, t, True)),
                        formula(t, m, L, a, b))
        critical.append((bounds, a, b))
    critical.sort()
    (_, hi), a, b = critical[0]
    assert all(hi < other[0] for other, _, _ in critical[1:])
    return hi, a, b


def reversals(rates):
    begin, a, b = thresholds(rates)
    m, L = rates[0], rates[-1]
    end = GRID if L == 2 else 3*GRID//10
    for repeat in (1, 2, 4):
        first = (a,)+(L, m)*repeat+(b,)
        second = (b,)+(m, L)*repeat+(a,)
        assert sorted(first) == sorted(second)
        def gap(t):
            return difference(lamp(first, t), lamp(second, t))

        print(f"  r={repeat}, finite collision:", end=" ")
        left, right = crossing(gap, begin, end)
        high = gap(F(end, GRID))[1]
        margin = int(-high*10**6)
        assert high < -F(margin, 10**6) < 0
        print(f"    at x={F(end, GRID)}: R(first)-R(second) < -{margin}/10^6")
        if L == 2 and repeat == 1:
            print("    second collision, reverse crossing:", end=" ")
            later = crossing(lambda t: difference(lamp(second, t), lamp(first, t)),
                             3*GRID, 4*GRID)
            for j in (left, right, *later):
                t = F(j, GRID)
                cross_check(gap(t), exponential_sum(t, [(t-4, 1), (4*(t+1), 2)]))


def alternate_key(word):
    return tuple(-v if i % 2 else v for i, v in enumerate(word))


def enumerate_words(rates, time, size):
    """An absolute probability comparison of every same-list neighbor."""
    by_list = {}
    smallest = F(1)
    for word in product(rates, repeat=size):
        by_list.setdefault(tuple(sorted(word)), []).append(word)
    for words in by_list.values():
        previous = None
        correction = None
        for word in sorted(words, key=alternate_key):
            # At every Poisson tick the correction due to a common infinite
            # tail is identical within one multiset, even before integration.
            change = tuple(a-b for a, b in zip(ticks(word+(rates[0],)*2, True),
                                                ticks(word, False)))
            if correction is None:
                correction = change
            assert correction == change
            low, high = lamp(word, time)
            if previous is not None:
                assert previous < low
                smallest = min(smallest, low-previous)
            previous = high
    assert smallest > F(int(smallest*10**15), 10**15)
    print(f"  n={size}, x={time}: {len(rates)**size} words, {len(by_list)} lists; "
          f"minimum in-list gap > {int(smallest*10**15)}/10^15")


def extreme(prefix, unused, maximum):
    remaining = sorted(unused)
    while remaining:
        take_large = maximum != bool(len(prefix) % 2)
        prefix += (remaining.pop(-1 if take_large else 0),)
    return prefix


def decode(rates, time, reading):
    """Up to the threshold, test only two extremal completions per candidate."""
    remaining = sorted(rates)
    prefix = ()
    while remaining:
        possible = []
        for rate in sorted(set(remaining)):
            tail = remaining.copy()
            tail.remove(rate)
            start = prefix+(rate,)
            least = lamp(extreme(start, tail, False), time)[0]
            most = lamp(extreme(start, tail, True), time)[1]
            if least <= reading[1] and most >= reading[0]:
                possible.append(rate)
        if len(possible) != 1:
            raise ValueError("reading outside model or resolution insufficient")
        prefix += (possible[0],)
        remaining.remove(possible[0])
    return prefix


def demo():
    word = (4, 1, 2, 2, 1, 4, 1, 4, 2, 4, 1, 2)
    time = F(1, 4)
    precision = 10**15
    lo, hi = lamp(word, time)
    value = int(precision*lo)
    assert value == int(precision*hi)
    reading = F(value, precision), F(value+1, precision)
    assert value == 559925866219034
    result = decode(sorted(word), time, reading)
    assert result == word
    print(f"At x={time}, reading [{value}, {value+1}] / {precision}: {result}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    for alphabet, clock in (((1, 2), F(3, 4)), ((1, 2, 4), F(1, 4))):
        reversals(alphabet)
        enumerate_words(alphabet, clock, 8)
    demo()
