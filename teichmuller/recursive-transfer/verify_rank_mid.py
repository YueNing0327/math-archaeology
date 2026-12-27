"""Exact middle-step certificate. Run python -B verify_rank_mid.py.

The continuous estimates and the meaning of the cells are in rank-mid.md.
Coordinates use denominator N; functions are rounded outwards at scale M.
Only the standard library is needed.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt

N = 1 << 20
M = 1 << 30
P = Q(9411, 1000)
GAMMA = 1 - 1/P
GAMMA_UP = Q(447, 500)


def require(test, detail):
    if not test:
        raise ArithmeticError(detail)


def check_low():
    """h_P(v) <= D_2(v); v>=1/2 is immediate from omega <= 1."""
    todo = [(Q(0), Q(1, 2), 0)]
    cells = depth = 0
    while todo:
        a, b, level = todo.pop()
        # h is decreasing. Weighted harmonic mean <= geometric mean
        # gives (1-a)^.411 >= (1-a)/(1-.589*a).
        h = (P-1 if a == 0 else
             GAMMA*(1-a)*(1-(1-a)**10/(1-Q(589, 1000)*a))/a)
        if (h+3)**2*b <= 8:
            cells += 1
            depth = max(depth, level)
        else:
            require(level < 25, ("low undecided", a, b))
            mid = (a+b)/2
            todo.extend([(a, mid, level+1), (mid, b, level+1)])
    print(f"PASS: h_P <= D_2, {cells} low intervals, depth {depth}")


def d_floor(num, den):
    """floor(M D_2(num/den)); 0 < num <= den."""
    if 2*num <= den:
        return isqrt(8*M*M*den//num)-3*M
    return M*den//num-M


@lru_cache(None)
def tangent_upper(x):
    """Strict upper integer enclosure of M D_2(t_opt(x/N))."""
    if 4*x >= N:
        return isqrt(M*M*N//x)-M+1
    a = 16*M**3*N//x
    lo, hi = 0, 1 << ((a.bit_length()+2)//3)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**3 <= a:
            lo = mid
        else:
            hi = mid
    require(lo**3 <= a < hi**3, "cube root")
    return hi-3*M


@lru_cache(None)
def gain_upper(q0, n):
    """Ceil M times the convex upper polynomial for omega'(q0/N*(1-u))."""
    den = N*n
    divisor = 10**6 * den**9
    return tuple((8411*M*(den-j)**8*(1000*den-411*j)+divisor-1)//divisor
                 for j in (q0*(n-i) for i in range(n+1)))


def debt_upper(x0, q0, l1):
    """Ceil M times max_{0<=t<=1} (A*t-B*t^2/2)."""
    den = N*N-x0*l1
    a = GAMMA_UP-Q(x0*(N-l1), den)
    b = Q(x0*q0, den)
    if a <= 0:
        return 0
    value = a-b/2 if a >= b else a*a/(2*b)
    return -((-M*value)//1)


def cover(x0, x1, q0, q1, l0, l1):
    """Return a proof label; '' asks the caller to bisect the cell."""
    if 8*x0 >= 7*N and 10*q0 >= 9*N:
        return "corner"
    den = N*N-x0*l1
    ell = max(l0, q1)
    budget = d_floor(x1*q1, N*N)-debt_upper(x0, q0, l1)
    tangent = tangent_upper(x1)
    if budget < tangent:
        return ""
    # D_2(min(t_opt(x), x*w)) = max(D_2(t_opt(x)), D_2(x*w)).
    # Capping x*w at 1 does not affect this maximum.
    def upper(w, n):
        divisor = N*N*n
        return max(tangent, d_floor(min(divisor, x1*w), divisor)+1)

    middle = upper(2*ell, 1)
    for n in (8, 32, 128):
        # y=0 in the displacement variable, y=l, and the terminal point.
        # Rank bin i represents u in [i/n,(i+1)/n].
        scale = N*n
        k = gain_upper(q0, n)
        limit = 2*n*scale*budget
        total = 0
        for i in range(n):
            initial = upper(n*ell+q1*i, n)
            end_y = n*N-q1*(n-i)
            position = M*x0*max(0, end_y-n*l1)//(n*den)
            terminal = upper(n*ell+end_y, n)-position
            value0, value1 = k[i], k[i+1]
            top0 = max(scale*initial, scale*terminal+n*(N-q0)*value0)
            top1 = max(scale*initial, scale*terminal+n*(N-q0)*value1)
            if n*l0 <= n*N-q0*(n-i-1):
                length = min(n*(N-q0), n*l1-q0*i)
                top0 = max(top0, scale*middle+length*value0)
                top1 = max(top1, scale*middle+length*value1)
            total += top0+top1
            # Remaining maxima are at least the initial-branch tangent.
            if total+2*(n-i-1)*scale*tangent > limit:
                break
        else:
            if total <= limit:
                return f"rank-{n}"
    return ""


def check_high():
    require(P == Q(9411, 1000) and GAMMA <= GAMMA_UP < Q(9, 10),
            "exponent and gamma")
    require(Q(8, 7) < Q(107, 100)**2, "corner square root")
    require(Q(17, 100) <= 2*Q(9, 10)*Q(1, 10), "corner loss")
    todo = [(0, N, 0, N, 0, N, 0)]
    counts = Counter()
    nodes = depth = 0
    while todo:
        x0, x1, q0, q1, l0, l1, level = todo.pop()
        nodes += 1
        depth = max(depth, level)
        if q0 > l1:
            counts["empty"] += 1
            continue
        l0, q1 = max(q0, l0), min(q1, l1)
        cell = (x0, x1, q0, q1, l0, l1)
        label = cover(*cell)
        if label:
            counts[label] += 1
            continue
        widths = (x1-x0, 2*(q1-q0), l1-l0)
        i = 2*widths.index(max(widths))
        mid = (cell[i]+cell[i+1])//2
        require(cell[i] < mid < cell[i+1] and level < 64,
                ("unresolved high cell", cell))
        lower, upper = list(cell), list(cell)
        lower[i+1] = upper[i] = mid
        todo.extend([(*lower, level+1), (*upper, level+1)])
    require(nodes == 2*sum(counts.values())-1, "tree accounting")
    print(f"PASS: high cells {dict(sorted(counts.items()))}; "
          f"{sum(counts.values())} leaves, max depth {depth}")


if __name__ == "__main__":
    check_low()
    check_high()
