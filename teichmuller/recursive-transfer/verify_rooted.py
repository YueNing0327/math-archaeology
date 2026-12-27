"""Exact rational checks for the five-dimensional rooted cycles. Python 3.9+."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt

SCALE = 10**12
GAMMA = Q(17, 19)


def check(statement):
    if not statement:
        raise ArithmeticError("rational inequality failed")


@lru_cache(None)
def root_down(x, degree):
    if not (x >= 0 and degree in (2, 3)):
        raise ValueError("expected nonnegative input and degree 2 or 3")
    n = x.numerator * SCALE**degree // x.denominator
    if degree == 2:
        lower = isqrt(n)
    else:
        lower, upper = 0, 1 << ((n.bit_length() + 2) // 3)
        while upper - lower > 1:
            middle = (lower + upper) // 2
            if middle**3 <= n:
                lower = middle
            else:
                upper = middle
    check(lower**degree <= n < (lower + 1)**degree)
    return Q(lower, SCALE)


def D(k, x, upward):
    def root(y, degree):
        return root_down(y, degree) + (Q(1, SCALE) if upward else 0)
    if k == 2:
        return 2 * root(2 / x, 2) - 3 if x <= Q(1, 2) else 1 / x - 1
    if k == 3:
        return 3 * root(2 / x, 3) - 4 if x <= Q(1, 4) else 2 * root(1 / x, 2) - 2
    raise ValueError("only D2 and D3 are needed")


@lru_cache(None)
def omega_up(q):
    return GAMMA * (1 - (1-q)**9 * root_down(1-q, 2))


def interval_proof(k, length, c):
    whole = D(k, length, True)
    stack = [(Q(1, 64), Q(2, 3), 0)]
    leaves = depth = 0
    while stack:
        a, b, level = stack.pop()
        rhs = c + a * (D(k, length * a, False) - whole) / (1-a)
        if omega_up(b) <= rhs:
            leaves += 1
            depth = max(depth, level)
        else:
            check(level < 30)
            t = (a+b)/2
            stack.extend(((a,t,level+1),(t,b,level+1)))
    return leaves, depth


def main():
    v, u = Q(63, 625), Q(367911, 10**6)
    check((1-v)**9411 < u**1000)
    h = Q(8411, 9411) * (1-v) * (1-u) / v
    check((h+5)**4 > 1024/v)
    print("R5 < 9411/1000 at v =", v)
    check(Q(2, 3) > Q(17, 21)**2)
    for k in (2, 3):
        check(D(k, Q(1, 64), False) >= Q(17, 2))
    for k, length, c in (
        (2, Q(1), Q(0)), (3, Q(1,2), Q(0)),
        (3, Q(3,4), Q(1,10)), (3, Q(1), Q(9,50))
    ):
        leaves, depth = interval_proof(k, length, c)
        print(f"D{k} L={length} c={c}: {leaves} intervals, depth {depth}")


if __name__ == "__main__":
    main()
