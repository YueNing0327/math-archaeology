"""Reproduce the finite checks in coprime-mass.md, not the asymptotic proof.

The weighted sums use *ordered*, unsieved pairs. Only the last two examples
use the unordered cube-root sieve from balance.py. Python 3.11+, stdlib only.
"""

from math import copysign, fsum, gcd, isclose, log, log2

from balance import classify
from pair_sieve import cube_floor, prime_flags


def weights(limit, primes):
    """Count log(p) just once for a prime square, not log(p**2)."""
    values = [0.0] * (limit + 1)
    for i, p in enumerate(primes):
        if p * p > limit:
            break
        for j in range(i, len(primes)):
            q = primes[j]
            if p * q > limit:
                break
            values[p * q] = log(p if p == q else p * q)
    return values


def split_mass(n, semiprimes, weight):
    """The first summand runs over the whole range: no diagonal correction."""
    coprime, shared = [], []
    for a in semiprimes:
        if a >= n:
            break
        b = n - a
        if weight[b]:
            group = coprime if gcd(a, b) == 1 else shared
            group.append(weight[a] * weight[b])
    return fsum(coprime), fsum(shared)


def check_family(limit, primes, weight):
    tested = 0
    for p in primes:
        if p <= 7:
            continue
        r = 5 if (9 + 5 * p) % 4 == 0 else 7
        n = 9 + r * p
        if n > limit:
            continue
        if n % 4 or gcd(9, r * p) != 1 or weight[9] * weight[r * p] <= 0:
            raise AssertionError((n, p, r))
        tested += 1
    print("Checked N = 9 + rp examples:", tested)


def check_table(n, primes, expected_pair):
    labels = classify(n, cube_floor(n), [p for p in primes if p <= n])
    counts = [0, 0, 0]
    double = []
    for a in range(2, n // 2 + 1):
        b = n - a
        if labels[a] and labels[b]:
            kind = labels[a] + labels[b] - 2
            counts[kind] += 1
            if kind == 2:
                double.append((a, b, gcd(a, b)))
    if counts != [13, 7, 1] or double != [expected_pair]:
        raise AssertionError((n, counts, double))

    # Randomly orient an unordered pair, including on the diagonal.
    pp, mixed, ss = counts
    total = sum(counts)
    prime_rate = (2 * pp + mixed) / (2 * total)
    other = 1 - prime_rate
    joint = (pp / total, mixed / (2 * total), ss / total)
    independent = (prime_rate**2, prime_rate * other, other**2)
    information = fsum(
        multiplicity * mass * log2(mass / baseline)
        for multiplicity, mass, baseline in zip((1, 2, 1), joint, independent)
        if mass
    )
    determinant = 4 * pp * ss - mixed**2
    signed = copysign(information, determinant) if determinant else 0.0
    if not isclose(signed, 0.00007312937, abs_tol=5e-12):
        raise AssertionError((n, signed))
    print(f"N={n}: counts={counts}, (a,b,gcd)={double[0]}, J={signed:+.11f} bit")


def main():
    checkpoints = {100: 0.09968360801658, 1000: 0.51982412933049, 10000: 0.73919804964339}
    individual = {100: 0.14259219795601, 536: 0.73500845353815, 544: 0.67730396683323}
    limit = max(checkpoints)
    flags = prime_flags(limit)
    primes = [n for n in range(2, limit + 1) if flags[n]]
    weight = weights(limit, primes)
    semiprimes = [a for a, value in enumerate(weight) if value]
    coprime, shared = [], []
    for n in range(8, limit + 1, 2):
        if not flags[n // 2]:  # Exclude sums equal to twice a prime.
            e, c = split_mass(n, semiprimes, weight)
            coprime.append(e)
            shared.append(c)
            if n in individual:
                ratio = e / (e + c)
                if not isclose(ratio, individual[n], rel_tol=1e-12):
                    raise AssertionError(("single", n, ratio))
                print(f"N={n}: single coprime share {ratio:.4%}")
        if n in checkpoints:
            numerator = fsum(coprime)
            ratio = numerator / (numerator + fsum(shared))
            if not isclose(ratio, checkpoints[n], rel_tol=1e-12):
                raise AssertionError(("cumulative", n, ratio))
            print(f"X={n}: cumulative coprime {ratio:.4%}, shared {1-ratio:.4%}")

    check_family(limit, primes, weight)
    check_table(536, primes, (247, 289, 1))
    check_table(544, primes, (221, 323, 17))
    print("PASS: finite checks only.")


if __name__ == "__main__":
    main()
