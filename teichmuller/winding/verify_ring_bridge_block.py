"""Projective cut multiplicities and the sign-direction obstruction.

The note ring-bridge-block.md proves the all-dimensional statements.
Only the standard library is needed for these independent finite checks.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def require(ok, context):
    if not ok:
        raise ArithmeticError(context)


def cuts(n):
    return [(0,)+x for x in product((0, 1), repeat=n-1) if any(x)]


def size(c):
    return min(sum(c), len(c)-sum(c))


def hadamard(c):
    a, b, u, v = c
    return a+b-u-v, a-b+u-v, a-b-u+v


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def check_seven():
    points = [hadamard(c) for c in cuts(4)]
    axis = [p for p in points if not all(p)]
    corners = [p for p in points if all(p)]
    require(len(axis) == 3 and len(corners) == 4, points)
    require(all(sum(x != 0 for x in p) == 1 for p in axis), axis)
    require(all(abs(x) == 1 for p in corners for x in p), corners)
    forms = [r for r in product((-1, 0, 1), repeat=3) if 1 <= sum(x*x for x in r) <= 2
             and next(x for x in r if x) > 0]
    require(len(forms) == 9, forms)
    for r in forms:
        counts = tuple(sum(dot(r, p) == 0 for p in line) for line in (axis, corners))
        require(counts == ((2, 0) if sum(x*x for x in r) == 1 else (1, 2)), (r, counts))
    degree = sum(sum(x*x for x in r) for r in forms)
    for p in points:
        m = sum(sum(x*x for x in r) for r in forms if not dot(p, r))
        require((degree, m) == (15, 6), (p, degree, m))
    print("PASS: seven projective points, nine lines, degree-15 equality case.")


def check_fifteen():
    # Merge two labels; pull the four-label probability distribution back.
    normalized = Counter()
    axes, singles = Q(11, 49), Q(4, 49)
    for i, j in combinations(range(5), 2):
        local = Counter()
        for v in cuts(5):
            if v[i] == v[j]:
                w = v[:j]+v[j+1:]
                local[v] = axes if size(w) == 2 else singles
        require(sum(local.values()) == 1, local)
        normalized.update(local)
    p = {v: mass/10 for v, mass in normalized.items()}
    require(len(p) == 15 and sum(p.values()) == 1, p)
    for v, mass in p.items():
        require(mass == (Q(12, 245) if size(v) == 1 else Q(37, 490)), (v, mass))
    for i, j in combinations(range(5), 2):
        require(sum(t for v, t in p.items() if v[i] == v[j]) == Q(22, 49), (i, j))
    require(max(2*axes, axes+2*singles, 2*singles+Q(3, 2)*(axes-2*singles/3))
            == Q(22, 49), "weights")
    print("PASS: fifteen projective points, all ten mergers and hyperplane weights.")


def check_bounds():
    small = (1, 2, 4, 6, Q(54, 5))
    r = [Q(1)]
    for k in range(1, 100):
        r.append(Q(min(r[k-j]*small[j] for j in range(1, min(k, 4)+1))))
        require(r[k] >= r[k-1], ("monotonicity", k))
        require((4*r[k])**4 <= 5**4*small[4]**k, ("envelope", k))
        q = k
        bound = (r[k]-1)*q+r[k]*(k+2**k-2)
        require((8*bound)**4 <= 15**4*(16*small[4])**k, ("growth", k))
    for i in range(1, 20):
        for j in range(1, 20):
            x, y = r[i], r[j]
            a = (x-2)/(2*(x-1))
            b = (y-2)/(2*(y-1))
            # Intersection of m <= a*(1-e)+e and m <= (1-e)/2+b*e.
            e = (Q(1, 2)-a)/(Q(3, 2)-a-b)
            require(a*(1-e)+e == (1-e)/2+b*e == (x*y-2)/(2*(x*y-1)),
                    ("splitting", i, j))
    print("PASS: splitting, envelopes, and recurrence through k=99.")


def step(f):
    # Reduced bracket with p(u,v)=uv. A monomial is indexed by its exponents.
    n = len(next(iter(f)))+1
    out = Counter()
    for j in range(n):
        l = (j+1) % n
        for removed, sign in ((l, 1), (j, -1)):
            for mono, coeff in f.items():
                v = list(mono)
                v.insert(removed, 0)
                v[j] += 1
                v[l] += 1
                out[tuple(v)] += sign*coeff
    return {u: c for u, c in out.items() if c}


def check_obstruction(k, a):
    f = {(2*i+1, 4*a-2*i+1): (-1)**i*comb(2*a, i) for i in range(2*a+1)}
    for _ in range(k-1):
        f = step(f)
    require(not any(all(t % 2 == 0 for t in m) for m in f), "all-even projection")
    target = Counter()
    for j in range(k):
        for i in range(2*a+1):
            v = [1]+[2]*(k-1)+[1]
            v[j] += 2*i
            v[j+1] += 4*a-2*i
            target[tuple(v)] += (-1)**(j+i)*comb(k-1, j)*comb(2*a, i)
    measured = {v: c for v, c in f.items() if v[0] % 2 and v[-1] % 2
                and all(t % 2 == 0 for t in v[1:-1])}
    require(measured and measured == {v: c for v, c in target.items() if c},
            ("odd endpoint component", k, a))
    require(all(sum(v) == 2*k+4*a < 2**k for v in f), ("equation order", k, a))
    print("PASS: formal obstruction k =", k, "a =", a, ";", len(f), "terms.")


if __name__ == "__main__":
    check_seven()
    check_fifteen()
    check_bounds()
    for pair in ((5, 2), (6, 5), (7, 6)):
        check_obstruction(*pair)
