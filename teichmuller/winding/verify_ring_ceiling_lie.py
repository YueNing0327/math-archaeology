"""Exact, finite checks of the identities in ring-ceiling-lie.md.

The general depth bounds do not follow from the sizes of the examples.
No numerical evaluation of multiple zeta values. Standard library only.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod

import verify_ring_edge_depth_finite as finite
from verify_ring_edge_span import interleavings


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def weak(n, length):
    if length == 1:
        yield (n,)
        return
    for i in range(n+1):
        for tail in weak(n-i, length-1):
            yield (i,)+tail


def put_twos(word, counts):
    return (2,)*counts[0]+sum(((k,)+(2,)*r for k, r in zip(word, counts[1:])), ())


def insertions():
    n = 0
    for length in range(1, 5):
        for w in product((2, 3, 4), repeat=length):
            for m in range(5):
                direct = Counter(put_twos(w, b) for b in weak(m, length+1))
                via = Counter()
                for r in range(m+1):
                    for inc in weak(r, length):
                        raised = tuple(a+2*b for a, b in zip(w, inc))
                        for s in interleavings((2,)*(m-r), raised, True):
                            via[s] += (-1)**r
                require(direct == via, ("insertions", w, m))
                n += 1
    print("PASS:", n, "word-level insertion identities")


def shape(a):
    # Positions of positive internal exponents separate the high indices.
    k = len(a)-1
    cuts = [0]+[i for i in range(1, k) if a[i]]+[k]
    core = tuple(2+y-x for x, y in zip(cuts, cuts[1:]))
    b = (a[0],)+tuple(a[i]-1 for i in cuts[1:-1])+(a[-1],)
    w = put_twos(core, b)
    asc = "".join("1"+"0"*(x-1) for x in w)
    blocks = (2*a[0]+3,)+tuple(2*t+1 for t in a[1:-1])+(2*a[-1]+2,)
    marked = "0"+asc+"1"
    starts = [0]+[i+1 for i in range(len(marked)-1) if marked[i] == marked[i+1]]+[len(marked)]
    require(tuple(y-x for x, y in zip(starts, starts[1:])) == blocks, ("block", a))
    for count in range(sum(b)+1):
        via = Counter()
        for take in weak(count, len(b)):
            if any(t > r for t, r in zip(take, b)):
                continue
            tail = put_twos(core, tuple(r-t for t, r in zip(take, b)))
            via[tail] += prod(comb(r, t) for r, t in zip(b, take))
        direct = Counter()
        twos = [i for i, x in enumerate(w) if x == 2]
        for deleted in combinations(twos, count):
            direct[tuple(x for i, x in enumerate(w) if i not in deleted)] += 1
        require(direct == via, ("translation", a, count))
    return asc, blocks


def nonzero(f):
    return {p: v for p, v in f.items() if v}


def diff(f, direction):
    out = Counter()
    for p, c in f.items():
        for i, (r, a) in enumerate(zip(p, direction)):
            if r:
                out[p[:i]+(r-1,)+p[i+1:]] += c*a*r
    return nonzero(out)


def jet(f, point, order):
    for m in range(order):
        for t in weak(m, len(point)):
            val = 0
            for p, c in f.items():
                if all(x >= y for x, y in zip(p, t)):
                    val += c*prod(comb(x, y)*z**(x-y) for x, y, z in zip(p, t, point))
            if val:
                return False
    return True


def certificate(table, w, d, k):
    f = {}
    for a in weak((w-k-2)//2, k+1):
        word, _ = shape(a)
        value = table[int(word, 2)]
        power = tuple(2*t+int(i in (0, k)) for i, t in enumerate(a))
        if value:
            f[power] = value
    require(f, "nonempty polynomial")
    directions = [(1,)+v for v in product((1, -1), repeat=k)]
    for v in directions:
        require(jet(f, v, d-k), ("original order", w, v))
    g = f
    chosen = []
    for v in directions:
        next_g = diff(g, v)
        if next_g:
            chosen.append(v)
            g = next_g
    # A skipped direction annihilates all later derivatives too.
    missing = [v for v in directions if v not in chosen]
    require(missing and not diff(g, missing[0]), "missing direction")
    j = len(chosen)
    for v in directions:
        require(jet(g, v, max(0, d-k-j+int(v in chosen))), ("remaining order", w, v))
    n = w-k-j
    require(n+(2**k-1)*(d-k-j)+j <= 2**(k-1)*n, ("grid", w))
    print("PASS: degree", w-k, "in", k+1, "variables; surviving derivatives", j)
    return f


def multiply(f, g):
    out = Counter()
    for a, c in f.items():
        for b, v in g.items():
            out[tuple(x+y for x, y in zip(a, b))] += c*v
    return nonzero(out)


def seed(w, i, j):
    n = w-1
    p = {}
    for r in range(n+1):
        power = [0]*3
        power[i], power[j] = n-r, r
        p[tuple(power)] = Q(comb(n, r)*(2**(n+1)-1+(-1)**r), 2**n)
    return p


def cusp(f):
    eq = Counter()
    for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
        for a, b, t in ((3, 9, 1), (9, 3, -1), (5, 7, -3), (7, 5, 3)):
            for p, v in multiply(seed(a, i, j), seed(b, j, k)).items():
                eq[p] += t*v
    F = nonzero(eq)
    require(all(all(p) for p in F), "coordinate planes")
    odd = {p: v for p, v in F.items() if p[0]%2 and p[2]%2}
    require(set(odd) == set(f), "odd support")
    ratio = {f[p]/odd[p] for p in f}
    require(len(ratio) == 1 and abs(next(iter(ratio))) == 288, ("normalization", ratio))
    X, Y, Z = (-1, 1, 1), (1, -1, 1), (1, 1, -1)
    require(not diff(diff(diff(F, X), Y), Z), "three signs")
    G = diff(diff(F, X), Z)
    require(G, "mixed derivative")
    for v in ((1, 1, 1), X, Z):
        require(jet(G, v, 1), "weight-12 factors")
    print("PASS: block cusp, cut comparison and three directional factors")


def moments():
    # After taking u=1 and v=t, the degree-three residual is
    # (1+t)*(a*(1+t^2)+b*t); show the two test integrals are independent.
    for d in range(4, 35, 2):
        def integral(start, power):
            n = d-3
            return sum(Q((-1)**(n-i)*comb(n, i)*((start+1)**e-start**e), e)
                       for i in range(n+1)
                       for e in (n+i+power+1, n+i+power+2))
        for start in (0, 1):
            x, y, z = (integral(start, i) for i in range(3))
            require(y != 0, ("linear case", d))
            require((x+z)/y == Q(5, 2) if start == 0 else (x+z)/y < Q(5, 2),
                    ("cubic case", d))
    print("PASS: exact moments of the two remaining cases")


if __name__ == "__main__":
    insertions()
    for k in range(1, 6):
        for t in range(7):
            for a in weak(t, k+1):
                shape(a)
    print("PASS: block lengths and binomial placement counts")
    base = finite.delta()
    cusp(certificate(base, 12, 4, 2))
    certificate(finite.extend(base, 12, last=True), 15, 5, 3)
    moments()
