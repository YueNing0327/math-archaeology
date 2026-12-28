"""Exact finite inequalities behind budget.md and the five-by-five argument.

No point samples, field arithmetic or third-party packages. Each bound is
over all configurations satisfying the stated Hilbert-function conditions.
"""
from functools import lru_cache
from math import comb


def forms(n, degree):
    return comb(n + degree, n) if degree >= 0 else 0


@lru_cache(None)
def expansion(h, degree):
    """Descending (upper, lower) pairs in the Macaulay expansion."""
    assert degree >= 1 and h >= 0
    pairs = []
    for j in range(degree, 0, -1):
        if not h:
            break
        lo, hi = j, j + h
        while hi > lo + 1:
            middle = (lo + hi) // 2
            if comb(middle, j) <= h:
                lo = middle
            else:
                hi = middle
        pairs.append((lo, j))
        h -= comb(lo, j)
    assert not h and all(s[0] > t[0] for s, t in zip(pairs, pairs[1:]))
    return tuple(pairs)


def grow(h, j):
    return sum(comb(k + 1, i + 1) for k, i in expansion(h, j))


def restrict(h, j, number):
    """Green restriction by general linear forms, applied one at a time."""
    for _ in range(number):
        h = sum(comb(k - 1, i) for k, i in expansion(h, j))
    return h


def first_true(upper, condition):
    """For a nondecreasing predicate with condition(upper) and not condition(0)."""
    lower = 0
    assert condition(upper) and not condition(0)
    while upper > lower + 1:
        middle = (upper + lower) // 2
        if condition(middle):
            upper = middle
        else:
            lower = middle
    assert not condition(upper - 1)
    return upper


def tail(b, x):
    """Lower bounds on h[j] = H_y(j) - H_y(j-1) for 1 <= j <= b."""
    def enough(z):
        t = grow(z, b)
        return t + grow(t, b + 1) >= x

    h = [0] * (b + 1)
    h[b] = first_true(x, enough)
    for j in range(b - 1, 0, -1):
        h[j] = first_true(h[j+1], lambda z: grow(z, j) >= h[j+1])
    return h


def right_lower_bounds(n, m, x):
    """One value for every possible initial degree, grouping all d > n/2."""
    b = n - 2
    h = tail(b, x)
    for d in range(2, n//2 + 2):
        t = n-d if 2*d <= n else n//2
        initial = forms(m, t) - forms(m, t-d)
        yield initial + sum(h[t+1:])


def four():
    cases = 0
    gaps = []
    for n in range(4, 64):
        x = forms(n, 2) - 1
        target = comb(n+2, 3)
        bounds = list(right_lower_bounds(n, 4, x))
        cases += len(bounds)
        y = min(bounds)
        gaps.append(x+y-target)
        assert gaps[-1] > 0
        if n <= 10:
            print(f"({n},4): X>={x}, Y>={y}, total>={x+y}, target={target}")
    print(f"Four: {cases} degree cases, min excess {min(gaps)} at n={gaps.index(min(gaps))+4}")


def five():
    # h = H_x(3) <= 35, H_x(2) = 21 and H_x(5) >= 2h.
    table = []
    for h in range(21, 36):
        first = forms(5, 3) - h
        possible = [delta4 for delta4 in range(grow(h-21, 3)+1)
                    if delta4 + grow(delta4, 4) >= h]
        if not possible:
            continue
        h4 = h + min(possible)
        upper = forms(5, 4) - h4 - forms(2, 4) + restrict(h4, 4, 3)
        # Also check every possible quartic quotient dimension directly.
        for q in range(h4, forms(5, 4)+1):
            bound = forms(5, 4) - q - forms(2, 4) + restrict(q, 4, 3)
            assert bound <= upper < 3*first
        table.append((h, h4, restrict(h4, 4, 3), upper, 3*first))
    assert table == [(31, 45, 1, 67, 75), (32, 46, 1, 66, 72),
                     (33, 48, 1, 64, 69), (34, 49, 1, 63, 66),
                     (35, 50, 1, 62, 63)]
    print("Five: (h, H4 lower, Green, image upper, domain)", table)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    four()
    five()
