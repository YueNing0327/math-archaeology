"""Independent direct check for the *first* even sum where order two fails.

Does not import pair_sieve.py. Instead of using its event lists, detect events
by trial over each potential side. Count all surviving pairs up to a fixed cap
in order of increasing sum. Only then compare to the predicted breakpoint.
"""

from math import isqrt


def naive_prime(k):
    return k >= 2 and all(k % d for d in range(2, isqrt(k) + 1))


def scan(limit, cutoff):
    primes = [d for d in range(2, isqrt(limit) + 1) if naive_prime(d)]
    count = [-1] * (limit + 1)
    for k in range(2, limit + 1):
        count[k] = 0
        for d in primes:
            if d * d > k:
                break
            if k % d == 0:
                if d <= cutoff:
                    count[k] = -1
                    break
                count[k] += 1
    for n in range(4, limit + 1, 2):
        extra = 0
        first = None
        for a in range(2, n // 2 + 1):
            b = n - a
            if count[a] < 0 or count[b] < 0:
                continue
            r = count[a] + count[b]
            if r > 2:
                extra += 1 - r + r * (r - 1) // 2
                if first is None:
                    first = (a, b)
        if first:
            return n, first, extra
    raise AssertionError("no failure in scan")


def main():
    print("cutoff  p   q   predicted  observed  first_bad_pair  overcount")
    for cutoff in (0, 2, 3, 5, 7, 11, 13, 17, 19, 23):
        p, q = [d for d in range(cutoff + 1, 100) if naive_prime(d)][:2]
        predicted = p * p * (q + 1)
        actual, pair, extra = scan(30_000, cutoff)
        print(cutoff, p, q, predicted, actual, pair, extra)
        if (actual, pair, extra) != (predicted, (p * p, p * p * q), 1):
            raise AssertionError("first failure disagrees")
    print("PASS: every tested first failure matched, with exactly one spurious pair.")


if __name__ == "__main__":
    main()
