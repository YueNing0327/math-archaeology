"""Check the first-order balance on a finite interval, not a universal claim.

Classify survivors directly by generating primes and products of two large
primes, independently of the sieve's event lists. Reconcile all three counts
with the per-side sieve, including equal summands and prime squares.
"""

from itertools import takewhile
from math import isqrt

from pair_sieve import cube_floor, experiment, hits_below, prime_flags


def classify(limit, cutoff, primes):
    # 0 = excluded, 1 = prime, 2 = surviving semiprime (a square is allowed).
    labels = bytearray(limit + 1)
    for prime in primes:
        labels[prime] = 1
    large = [p for p in primes if p > cutoff]
    for i, p in enumerate(takewhile(lambda p: p * p <= limit, large)):
        for j in range(i, len(large)):
            value = p * large[j]
            if value > limit:
                break
            if labels[value]:
                raise AssertionError(("duplicate label", value))
            labels[value] = 2
    return labels


def main():
    limit = 10_000
    primes = [
        m for m in range(2, limit + 1) if all(m % d for d in range(2, isqrt(m) + 1))
    ]
    hits, truth = hits_below(limit), prime_flags(limit)
    previous = None
    tested = positive = corrected = 0
    minimum = None
    print("N  prime+prime  mixed  semiprime+semiprime  S0-S1")
    for n in range(4, limit + 1, 2):
        cutoff = cube_floor(n)
        if cutoff != previous:
            labels = classify(limit, cutoff, primes)
            previous = cutoff
        counts = [0, 0, 0]
        for a in range(2, n // 2 + 1):
            left, right = labels[a], labels[n - a]
            if left and right:
                counts[left + right - 2] += 1
        pp, mixed, ss = counts
        s0, s1, s2, estimate, actual, *_ = experiment(n, cutoff, hits, truth, True)
        if (s0, s1, s2, estimate, actual) != (
            pp + mixed + ss,
            mixed + 2 * ss,
            ss,
            pp,
            pp,
        ):
            raise AssertionError(("count mismatch", n, counts, s0, s1, s2))
        balance = pp - ss
        tested += 1
        positive += balance > 0
        corrected += ss > 0
        minimum = balance if minimum is None else min(minimum, balance)
        if n in (4, 16, 100, 1000, 10000):
            print(n, pp, mixed, ss, balance)
    print(
        "checked:",
        tested,
        "positive:",
        positive,
        "minimum:",
        minimum,
        "nonzero corrections:",
        corrected,
    )
    if (tested, positive, minimum, corrected) != (4999, 4999, 1, 4812):
        raise AssertionError("finite experimental results differ from balance.md")
    print("PASS: two counts agree on the stated finite sample only.")


if __name__ == "__main__":
    main()
