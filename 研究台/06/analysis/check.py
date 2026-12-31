"""Reproduce the finite n=10^8 example and the rational margins in Sections 4–5.

Python 3.9+; no network, dependencies, or file writes. Not a proof of the
asymptotic claim or of the prime number theorem in short intervals.
"""

from fractions import Fraction as F
from math import isqrt


def count_primes(lower: int, upper: int) -> int:
    """Trial-divisor sieve in (lower, upper], with lower >= sqrt(upper)."""
    if lower < isqrt(upper) or lower >= upper:
        raise ValueError("invalid interval")
    first = lower + 1
    alive = bytearray([1]) * (upper - lower)
    for divisor in range(2, isqrt(upper) + 1):
        start = (-first) % divisor
        alive[start::divisor] = bytes(len(alive[start::divisor]))
    return sum(alive)


def verify() -> None:
    # With T >= 2**46 n**8, delta <= 11/(2**23 n**(7/2)).
    margin = F(11, 2**23)
    step = F(3, 4)
    phase = F(1, 512 * 96)
    assert 1 - 2 * margin > step
    assert phase * step == F(1, 65536) > 8 * margin
    assert phase * step**3 > 4 * margin
    # Explicit count in Section 6.
    n, h, s_min, length = 10**8, 10**5, 430000, 584
    assert 2**26 < n - h < n < 2**27
    count = count_primes(n - h, n)
    assert count == 5454
    lhs = (s_min - 2 * h - 1) * count * 26
    assert lhs == 32_614_778_196 > 262 * n
    assert 2**262 > 2**46 * n**8
    assert length**3 <= 2 * n < (length + 1)**3
    bound = 1 + length * (length - 1) // 2 + (2 * n - 2) // (length + 1)
    assert bound == 512117 >= s_min
    print(f"n={n} primes={count} floor_case={s_min} upper_bound={bound}")
    print("rational margins and window checks passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please run without -O: checks require assertions.")
    verify()
