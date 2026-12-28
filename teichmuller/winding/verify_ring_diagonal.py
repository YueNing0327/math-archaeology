"""Rational and free-polynomial checks for ring-diagonal-square/depth.md.

Run with python -B [-O] verify_ring_diagonal.py. No external packages.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial
from random import Random


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def clean(p):
    return {e: c for e, c in p.items() if c}


def multiply(p, r):
    out = {}
    for i, c in p.items():
        for j, d in r.items():
            e = tuple(x+y for x, y in zip(i, j))
            out[e] = out.get(e, 0)+c*d
    return clean(out)


def expand(p, direction, new_variable):
    # Direct monomial substitution X -> X+v, or X -> X+T*v.
    result = {}
    for exponent, c in p.items():
        basis = {(): c}
        for a, v in zip(exponent, direction):
            basis = {e+(j,): coeff*comb(a, j)*v**(a-j)
                     for e, coeff in basis.items() for j in (range(a+1) if v else [a])}
        for e, value in basis.items():
            if new_variable:
                e = e+(sum(exponent)-sum(e),)
            result[e] = result.get(e, 0)+value
    return clean(result)


def degree(p, subset=None):
    if subset is None:
        return max(map(sum, p))
    return max(sum(e[i] for i in subset) for e in p)


def along(p, direction):
    return max(e[-1] for e in expand(p, direction, True))


def defect(p):
    n = len(next(iter(p)))
    order = min(min(map(sum, expand(p, v, False))) for v in product((0, 1), repeat=n))
    return degree(p)-2*order


def peel(p):
    n = len(next(iter(p)))
    a, i = max((degree(p, (i,)), i) for i in range(n))
    return i, a, {e[:i]+e[i+1:]: c for e, c in p.items() if e[i] == a}


def pair(p, i, j, sigma):
    n = len(next(iter(p)))
    a = degree(p, (i, j))
    t = degree(p, (i,))
    u = degree(p, (j,))
    plus = along(p, [int(k in (i, j)) for k in range(n)])
    loss = a-plus
    require(2*loss <= t+u-a+3*sigma, ("pair-loss", p))
    require(3*a <= degree(p)+t+u+4*sigma, ("pair-degree", p))
    return loss, plus


def tie(p, i, j, order):
    # Differentiate j before setting X_j = X_i; erase j afterwards.
    q = {}
    for e, c in p.items():
        if e[j] >= order:
            v = list(e)
            v[i] += v[j]-order
            del v[j]
            key = tuple(v)
            q[key] = q.get(key, 0)+c*comb(e[j], order)*factorial(order)
    return clean(q)

def polynomial_checks():
    # A point at infinity need not have the multiplicity suggested by the top form.
    p = {(2, 0): 1, (1, 1): -2, (0, 2): 1, (1, 0): 1}
    require(along(p, [1, 1]) == 1, "full directional degree vs top form")
    linear = [{(1, 0): 1, (0, 1): -1}, {(1, 0): 1, (0, 1): 1, (0, 0): -1},
              {(1, 0): 1}, {(0, 1): 1, (0, 0): -1},
              {(2, 0): 1, (0, 2): 2, (1, 0): -1, (0, 1): -2}]
    squares = 0
    for powers in product(range(3), repeat=len(linear)):
        f = {(0, 0): 1}
        for line, n in zip(linear, powers):
            for _ in range(n):
                f = multiply(f, line)
        q = defect(f)
        a, b = along(f, [1, 1]), along(f, [1, -1])
        require(abs(a-b) <= 3*q, ("square", powers))
        squares += 1

    rng = Random(408033)
    examples = []
    for dim in (3, 4, 5):
        def unit(i):
            return tuple(int(t == i) for t in range(dim))
        for size in range(2, 8):
            f = {(0,)*dim: 1}
            for i in range(size):
                a, b = rng.sample(range(dim), 2)
                f = multiply(f, {unit(a): 1, unit(b): -1})
            examples.append(f)
        for size in range(3, 7):
            f = {}
            for _ in range(12):
                v = [0]*dim
                for i in rng.choices(range(dim), k=size):
                    v[i] += 1
                f[tuple(v)] = rng.choice((-3, -1, 1, 3))
            examples.append(f)

    # Preserve a nontrivial pair whose restriction to the diagonal is identically zero.
    examples.append({(6, 2, 0): 1, (6, 1, 1): -2, (6, 0, 2): 1})
    # A case in which using the full loss as the order of differentiation would fail.
    examples.append({(6, 4, 1, 0): 1, (6, 3, 2, 0): -2,
                     (6, 2, 3, 0): 1, (6, 3, 1, 1): 1})
    # Sharp seven-point test: a,b,c,0 are the four labels; the three
    # pair-partition forms are a+b-c, a-b+c, a-b-c.  Up to scalar,
    # the product of their squared differences is the square of the
    # Vandermonde in the four original labels.
    e = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    sharp = {(0, 0, 0): 1}
    for j in range(3):
        sharp = multiply(sharp, {e[i]: 1 if i == j else -1 for i in range(3)})
        for _ in range(2):
            sharp = multiply(sharp, {e[j]: 1})
            for i in range(j):
                sharp = multiply(sharp, {e[i]: 1, e[j]: -1})
    require(degree(sharp) == 15 and defect(sharp) == 3, "seven-point control")
    examples.append(sharp)
    forced, smaller, triples = 0, 0, 0
    for example in examples:
        f = example
        while len(next(iter(f))) >= 3:
            dim = len(next(iter(f)))
            N, q = degree(f), defect(f)
            x, t, h = peel(f)
            y, u, hh = peel(h)
            z0, v, _ = peel(hh)
            z = z0+int(z0 >= y)
            require(defect(h) <= q and defect(hh) <= q, "defect after peeling")
            require(3*u <= N-t+4*q, "two steps")
            require(12*v <= 3*N-4*t+27*q, "three steps")
            loss, top = pair(h, y, z, q)
            choices = [j for j in range(loss+1)
                       if (a := tie(h, y, z, j)) and degree(a, (y-int(y > z),)) == top]
            require(choices, "no derivative survives")
            j = choices[0]
            forced += int(j > 0)
            smaller += int(j < loss)
            y0, z0 = y+int(y >= x), z+int(z >= x)
            f1 = tie(f, y0, z0, j)
            i, k = x-int(x > z0), y0-int(y0 > z0)
            require(degree(f1, (i, k)) >= t+top, "marked joint degree")
            require(defect(f1) <= q+j, "defect after merging")
            pair(f1, i, k, q+j)
            triples += 1
            f = h
    require(forced and smaller, "both merge controls must be exercised")
    print(f"PASS: {squares} affine squares, {triples} triples, "
          f"{forced} positive derivative orders, {smaller} below the loss.")

def constants():
    lo, hi = Q(692405781671980, 10**15), Q(692405781671981, 10**15)
    cubic = lambda a: (a-Q(1, 3))**3-Q(5, 108)
    require(cubic(lo) < 0 < cubic(hi), "alpha")
    bmin, bmax = 1/(12*hi), 1/(12*lo)
    cmin = bmin+(lo-Q(1, 3))/2
    cmax = bmax+(hi-Q(1, 3))/2
    dmax = Q(4, 3)+(hi-Q(1, 3))/2
    hmin, hmax = 9/(4*(1-lo)), 9/(4*(1-hi))
    require((Q(49, 5)*hi+35*bmax+hmax)*hi**6 < Q(27, 4)*cmin, "leading constant")
    require(hmin-dmax > 19*cmax, "additive constant")
    # For q>=6 the ratio of successive left sides is at most 6/5,
    # whereas on the right the ratio is 2*alpha.
    require(Q(27, 4)*(2*6-2) <= 18*(2*lo)**6 and 2*lo > Q(6, 5), "tail ceiling")

    old = [Q(1)]
    for k in range(1, 25):
        old.append(min(old[k-j]*a for j, a in ((1, 2), (3, 6), (4, Q(54, 5))) if k >= j))
        old_limit = old[k]*(2**k+2*k-2)-k
        if k <= 5:
            require(old_limit < Q(27, 4)*(2/hi)**k, ("initial", k))
        if k == 6:
            require(old[4] == Q(54, 5) and old[k] == 36, "terminal estimates")
            require(Q(27, 4)*hi**(-k)-18 > old[5], "monotone join")
        if k in (8, 9, 12, 16):
            low_limit = (Q(27, 4)*hi**(-k)-18)*(2**k+2*k-2)-k
            new_limit = (Q(27, 4)*lo**(-k)-18)*(2**k+2*k-2)-k
            require(low_limit//1 == new_limit//1 < old_limit//1, "integer certificate")
            print("q", k, "old", old_limit//1, "new", new_limit//1)
        if k == 8:
            require(new_limit < 29990 < 30000 <= old_limit, "comparison weight")
    require(2**8*27*hi**(-8) < 4*33000, "coarse bound")
    print("PASS: cubic root, rational telescoping bounds and all small q.")


if __name__ == "__main__":
    polynomial_checks()
    constants()
