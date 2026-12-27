"""Finite certificates for the factorial-frequency cosine example (Python 3).

K=j!, a=floor(K/log K), L=c*a, D=(L+a)!(L-a)!.
P(y)=prod_{-L<=h<=L, h!=a} (ay-h)/(a-h).
T=exp(-K)/(2 a!). E is the sum of the absolute values of ALL terms
after filtering except the positive frequency (K,a), divided by T.
All numerical bounds below use integers and exact rational arithmetic.
"""

from fractions import Fraction
from functools import lru_cache
from math import ceil, factorial, floor


def log_series(z):
    # log((1+z)/(1-z)). For 0<=z<=1/3 the omitted tail is at most
    # 2*(1/3)^33 / (33*(1-1/9)) < 10^-16.
    return 2 * sum(z**k / k for k in range(1, 33, 2))


LOG_TWO_LOWER = log_series(Fraction(1, 3))


@lru_cache(None)
def log_lower(n):
    if n < 1:
        raise ValueError("Expected a positive integer")
    p = n.bit_length() - 1
    return p * LOG_TWO_LOWER + log_series(Fraction(n - 2**p, n + 2**p))


def log_upper(n):
    return log_lower(n) + Fraction(n.bit_length(), 10**16)


def factorial_lower(n):
    # log(n!) lies between the integral of log on [1,n] and that + log(n).
    return n * log_lower(n) - n + 1


def factorial_upper(n):
    return (n + 1) * log_upper(n) - n + 1


def check(j, c):
    K = factorial(j)
    a = floor(K / log_upper(K))
    if a != floor(K / log_lower(K)) or c <= 1:
        raise ArithmeticError("Uncertified parameters")
    L = c * a
    N = L + 1
    params = f"K={K:>10}  a={a:>8}  L={c}a"

    # In the K block both signs disappear through n=L except the target.
    # For n>L, the positive sign gives exactly
    # b_n = a! (n/a)^K (n+L)! / (n! (n-L-1)! (n-a) D).
    # The negative sign replaces n-a by n+a, so it is smaller.
    first_lower = (
        factorial_lower(a) + K * (log_lower(N) - log_upper(a))
        + factorial_lower(N + L) - factorial_upper(N) - log_upper(N - a)
        - factorial_upper(L + a) - factorial_upper(L - a)
    )
    if first_lower > 0:
        print(f"{params}  log(E) >= {floor(first_lower)}  (one term alone)")
        return False

    # b_(n+1)/b_n <= 2 exp(K/N)/(n-L) <= Q/(n-L).
    # Sum over n>=N, including the other sign: <= 2 b_N exp(Q).
    Q = 2 ** (1 + ceil(K / (N * log_lower(2))))
    common = (log_upper(2) + factorial_upper(a)
              - factorial_lower(L + a) - factorial_lower(L - a))
    same = (common + K * (log_upper(N) - log_lower(a))
            + factorial_upper(N + L) - factorial_lower(N) - log_lower(N - a) + Q)

    # Other blocks lambda=m!, m!=j. Bound |P(y)| by
    # (L+a)^(2L)/D * (1+|y|^(2L)), then separate lambda and n.
    bounds = [same]
    t = floor(log_lower(a))
    for r in (K, K + 2 * L):
        # sum_n (n/a)^r/n! <= (r/(e*t*a))^r exp(exp(t)), exp(t)<=a.
        moment = a + r * (log_upper(r) - 1 - log_lower(t) - log_lower(a))
        base = common + 2 * L * log_upper(L + a) + moment
        # exp(K-lambda)*(lambda/K)^r increases up to K; use lambda<=K/j.
        low = log_upper(j - 1) + K - K // j - r * log_lower(j)
        # Beyond (j+1)K, include every integer; successive ratio <=1/2.
        if -1 + Fraction(r, (j + 1) * K) > -log_upper(2):
            raise ArithmeticError("Geometric tail needs a different ratio")
        high = log_upper(2) - j * K + r * log_upper(j + 1)
        bounds.extend((base + low, base + high))

    exponent = ceil(max(bounds) + log_upper(len(bounds)))
    if exponent >= 0:
        raise ArithmeticError("No decisive upper bound")
    print(f"{params}  log(E) <= {exponent}  (all residual terms)")
    return True


if __name__ == "__main__":
    for j in range(5, 10):
        if check(j, 2):
            raise ArithmeticError("Expected a large first omitted term")
    for j in range(7, 13):
        if not check(j, 3 if j < 10 else 2):
            raise ArithmeticError("Expected dominance of the target")
