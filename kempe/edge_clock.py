"""Exact inversion of the reflected clock at two edges (standard library).

    python -B kempe/edge_clock.py

Rates, L and epsilon are rational. Each observed derivative jump is one
real scalar, stored as {t: coefficient} for sum coefficient * exp(-t*L).
Jumps are right limit minus left limit, first at +L, then at -L.
Only internal cuts are included. Never use the unweighted background.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, factorial, prod


def add(target, factor, source):
    """Add a multiple of a formal exponential sum, dropping zeros."""
    for t, value in source.items():
        updated = target.get(t, 0)+factor*value
        if updated:
            target[t] = updated
        else:
            target.pop(t, None)


@cache
def density(rates):
    """Partial fractions: f(y) = sum_t polynomial_t(y) exp(-t y)."""
    result = {}
    for t in sorted(set(rates)):
        m = rates.count(t)
        # Expand (s+t)^m times the Laplace transform at s=-t.
        coeffs = [Q(prod(rates))]+[Q(0)]*(m-1)
        for u in rates:
            if u != t:
                for j in range(m):
                    coeffs[j] = (coeffs[j]-(coeffs[j-1] if j else 0))/(u-t)
        result[t] = tuple(c/factorial(j) for j, c in enumerate(reversed(coeffs)))
    return result


@cache
def primitive(a, b, power, depth):
    """Series of exp(ax) * integral_0^(x/2) exp(-(a+b)q) q^power dq.

    Evaluate the full antiderivative at both endpoints before truncation.
    """
    h = a+b
    scale = Q(factorial(power))/h**(power+1)
    out = []
    for j in range(depth+1):
        upper = sum(((a-b)/2)**(j-k)*(h/2)**k/(factorial(j-k)*factorial(k))
                    for k in range(min(j, power)+1))
        out.append(scale*(a**j/factorial(j)-upper))
    assert not any(out[:power+1])
    return tuple(out)


@cache
def integral(large, small, limit, depth):
    """Forward model: integrate f_large(L-x+q)*f_small(q), 0<q<x/2."""
    out = [{} for _ in range(depth+1)]
    for a, p in density(large).items():
        for b, r in density(small).items():
            for i, pi in enumerate(p):
                for j, rj in enumerate(r):
                    # (L-x+q)^i = sum_k binom(i,k) q^k (L-x)^(i-k).
                    for k in range(i+1):
                        terms = primitive(a, b, j+k, depth)
                        factor = pi*rj*comb(i, k)
                        for h in range(min(i-k, depth)+1):
                            scale = factor*comb(i-k, h)*(-1)**h*limit**(i-k-h)
                            for d in range(depth-h+1):
                                if terms[d]:
                                    add(out[d+h], scale, {a: terms[d]})
    assert not any(out[:len(small)])
    return out


def observe(rates, limit, epsilon, depths=None):
    """Return jumps of orders 1..depth on the two sides (+L, -L)."""
    rates = tuple(map(Q, rates))
    n = len(rates)
    limit, epsilon = Q(limit), Q(epsilon)
    if not rates or min(rates) <= 0 or limit <= 0 or not epsilon:
        raise ValueError("Use positive rates and L, and nonzero epsilon")
    if depths is None:
        depths = (n//2, n//2)
    if len(depths) != 2 or min(depths) < 0 or max(depths) >= n:
        raise ValueError("Use two depths between 0 and N-1")
    result = []
    for positive, depth in zip((True, False), depths):
        jumps = [{} for _ in range(depth)]
        for j in range(1, n):
            d = int((j+1) % 2 == n % 2)-int(j % 2 == n % 2)
            left, right = sorted(rates[:j]), sorted(rates[j:])
            large, small = (left, right) if positive else (right, left)
            terms = integral(tuple(large), tuple(small), limit, depth)
            for r in range(1, depth+1):
                # At +L, the added term lives on the left, with x=L-y.
                sign = (-1)**(r+1) if positive else 1
                add(jumps[r-1], epsilon*d*sign*factorial(r), terms[r])
        result.append(tuple(jumps))
    return tuple(result)


@cache
def jets(rates, point, depth):
    """Normalized derivatives by differentiating each polynomial times exp."""
    out = [{} for _ in range(depth+1)]
    for t, poly in density(rates).items():
        for k in range(depth+1):
            value = Q(0)
            for c in reversed(poly):
                value = value*point+c
            if value:
                out[k][t] = value/factorial(k)
            poly = tuple(j*next_c-t*c for j, (c, next_c) in
                         enumerate(zip(poly, poly[1:]+(0,)), 1))
    return out


@cache
def moment(i, j):
    """Integral of (z-1)^i z^j on [0,1/2]."""
    return sum(Q((-1)**(i-h)*comb(i, h), (j+h+1)*2**(j+h+1)) for h in range(i+1))


@cache
def correction(large, small, limit, depth):
    """Independent inverse-side expansion after the substitution q=x*z."""
    a = jets(large, limit, depth-1)
    b = [sum(row.values()) for row in jets(small, 0, depth-1)]
    out = [{} for _ in range(depth+1)]
    for j, c in enumerate(b):
        if c:
            for i in range(depth-j):
                add(out[i+j+1], c*moment(i, j), a[i])
    return out


def peel(inventory, limit, epsilon, jumps, positive):
    """Read from the outside inward. Each side starts with the full inventory."""
    remaining, known = list(inventory), []
    n, depth = len(remaining), len(jumps)
    residual = [{} for _ in range(depth+1)]
    for r, jump in enumerate(jumps, 1):
        sign = (-1)**(r+1) if positive else 1
        add(residual[r], sign/(epsilon*factorial(r)), jump)
    for k in range(1, depth+1):
        d = (-1)**(k+1) if positive else (-1)**(n-k+1)
        f, derivative = jets(tuple(remaining), limit, 1)
        numerator = {}
        add(numerator, Q(2**k*factorial(k), d)/prod(known), residual[k])
        add(numerator, -1, derivative)
        # The numerator is t*f(L), with f(L)>0. Exact rational division:
        # find a proportionality factor, then check the whole identity.
        key = next(iter(f))
        t = numerator.get(key, 0)/f[key]
        if t not in remaining or numerator != {a: t*c for a, c in f.items()}:
            raise ValueError("Jump incompatible with the unordered rates")
        remaining.remove(t)
        known.append(t)
        terms = correction(tuple(remaining), tuple(sorted(known)), limit, depth)
        for r in range(k, depth+1):
            add(residual[r], -d, terms[r])
        if residual[k]:
            raise ValueError("Inconsistent recovered cut")
    return tuple(known)


def recover(inventory, limit, epsilon, positive, negative):
    """Recover order from an unordered list and the two derivative-jump lists."""
    rates = tuple(sorted(map(Q, inventory)))
    n = len(rates)
    limit, epsilon = Q(limit), Q(epsilon)
    if not rates or min(rates) <= 0 or limit <= 0 or not epsilon:
        raise ValueError("Use positive rates and L, and nonzero epsilon")
    if max(len(positive), len(negative)) >= n or len(positive)+len(negative) < n-1:
        raise ValueError("Require depths a,b <= N-1 and a+b >= N-1")
    right = peel(rates, limit, epsilon, positive, True)[::-1]
    left = peel(rates, limit, epsilon, negative, False)
    overlap = len(left)+len(right)-n
    if overlap > 0 and left[-overlap:] != right[:overlap]:
        raise ValueError("Opposite ends disagree in their overlap")
    if overlap < 0:
        middle = sum(rates)-sum(left)-sum(right)
        order = left+(middle,)+right
    else:
        order = left+right[overlap:]
    if tuple(sorted(order)) != rates:
        raise ValueError("Recovered order disagrees with the inventory")
    return order


def check_round_trips():
    count = 0
    for n in range(1, 7):
        for rates in product((1, 2, 3), repeat=n):
            data = observe(rates, 1, 1)
            assert recover(sorted(rates), 1, 1, *data) == rates
            count += 1
    print(f"{count} balanced round trips: all words on 1,2,3 of lengths 1..6.")
    for rates in [(3,)*9, (5, 2, 5, 7, 7, 2, 3, 5), (Q(2, 3), 3, Q(1, 2), 3, 2)]:
        for limit, epsilon in [(Q(3, 5), Q(-1, 2)), (Q(7, 3), Q(2, 7))]:
            data = observe(rates, limit, epsilon)
            assert recover(sorted(rates), limit, epsilon, *data) == rates
    print("Repeated rates, rational L and rates, both signs of epsilon: OK.")


def check_four():
    # L=epsilon=1. A pair (a,b) here denotes a*exp(-1)+b*exp(-2).
    first = ((2, -4), (0, 2))
    for rates, second in [((2, 1, 2, 1), ((-1, 6), (-4, 5))),
                          ((2, 2, 1, 1), ((-2, 8), (-4, 4)))]:
        data = observe(rates, 1, 1)
        for side, jets_ab in zip(data, zip(first, second)):
            for row, coeffs in zip(side, jets_ab):
                assert row == {i: c for i, c in enumerate(coeffs, 1) if c}
        assert recover(sorted(rates), 1, 1, data[0], data[1][:1]) == rates
    print("2121 vs 2211: same first jumps at both edges, distinct second jumps.")


def check_depths():
    for n in range(2, 10):
        rates = tuple(range(2, n+1, 2))+tuple(range(1, n+1, 2))
        plus, minus = observe(rates, 1, 1, (n-1, n-1))
        assert recover(sorted(rates), 1, 1, plus, minus) == rates
        for a in range(n):
            b = n-1-a
            assert recover(sorted(rates), 1, 1, plus[:a], minus[:b]) == rates
        for a in range(n-1):
            b = n-2-a
            swapped = rates[:b]+(rates[b+1], rates[b])+rates[b+2:]
            other_p, other_m = observe(swapped, 1, 1, (a+1, b+1))
            assert (plus[:a], minus[:b]) == (other_p[:a], other_m[:b])
            assert plus[a] != other_p[a] and minus[b] != other_m[b]
    print("N=2..9: all depth splits a+b=N-1 recover; N-2 admits an adjacent swap.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to keep the certificate checks.")
    check_round_trips()
    check_four()
    check_depths()
