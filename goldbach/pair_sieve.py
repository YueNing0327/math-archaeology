"""Two-stage inclusion/exclusion for unordered Goldbach representations.

All tests are for integer sums in small finite intervals. No imports outside
the Python standard library. Run python -B pair_sieve.py.
"""

from math import isqrt


def prime_flags(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[0:2] = bytes(2)
    for d in range(2, isqrt(limit) + 1):
        if flags[d]:
            flags[d * d :: d] = bytes((limit - d * d) // d + 1)
    return flags


def cube_floor(n):
    lo, hi = 0, 1
    while hi**3 <= n:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def hits_below(limit):
    # One event per prime and per side, with the local cutoff q*q <= side.
    # Generate the event labels without the target prime table.
    divisors = [
        k
        for k in range(2, isqrt(limit) + 1)
        if all(k % d for d in range(2, isqrt(k) + 1))
    ]
    hits = [[] for _ in range(limit + 1)]
    for q in divisors:
        for m in range(q * q, limit + 1, q):
            hits[m].append(q)
    return hits


def experiment(n, cutoff, hits, truth, check_each=False):
    remaining = first = second = actual = overcount = max_events = 0
    first_extra = None
    for a in range(2, n // 2 + 1):
        b = n - a
        target = truth[a] * truth[b]
        actual += target
        left, right = hits[a], hits[b]
        if (left and left[0] <= cutoff) or (right and right[0] <= cutoff):
            if target:
                raise AssertionError(("lost a prime pair", n, a, b, cutoff))
            continue
        r = len(left) + len(right)
        remaining += 1
        first += r
        second += r * (r - 1) // 2
        max_events = max(max_events, r)
        prediction = 1 - r + r * (r - 1) // 2
        if check_each and (len(left) > 1 or len(right) > 1 or prediction != target):
            raise AssertionError((n, a, b, left, right, prediction, target))
        if prediction != target and first_extra is None:
            first_extra = (a, b, left, right, prediction)
        if r >= 3:
            overcount += (r - 1) * (r - 2) // 2
    count = remaining - first + second
    if count - actual != overcount:
        raise AssertionError(("incorrect remainder", n, cutoff, count, actual))
    return (remaining, first, second, count, actual, max_events, first_extra)


def main():
    maximum = 100_000
    ground_truth = prime_flags(maximum)
    hits = hits_below(maximum)
    print(
        "N, cutoff: remaining, single hits, double intersections, estimate, truth, peak, first excess"
    )
    for n in (100, 1000, 10_000, 100_000):
        for cutoff in (0, cube_floor(n)):
            print(n, cutoff, experiment(n, cutoff, hits, ground_truth, cutoff > 0))
    limit = 10_000
    cases = pairs = 0
    for n in range(4, limit + 1, 2):
        cutoff = cube_floor(n)
        if not (cutoff**3 <= n < (cutoff + 1) ** 3):
            raise AssertionError(("cube root", n))
        experiment(n, cutoff, hits, ground_truth, True)
        cases += 1
        pairs += n // 2 - 1
    print("PASS: all", cases, "even N from 4 to", limit, ";", pairs, "candidate pairs")


if __name__ == "__main__":
    main()
