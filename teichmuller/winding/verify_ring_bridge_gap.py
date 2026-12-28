"""Exact polynomial certificate for the normal-jet obstruction.
All polynomials are over Q[C,D,S,p], with respective degrees 1,1,1,2.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import comb, prod

import verify_ring_edge_span as words


def require(test, detail):
    if not test:
        raise ArithmeticError(detail)


class Poly(dict):
    def __init__(self, x=0):
        if isinstance(x, dict):
            super().__init__((a, c) for a, c in x.items() if c)
        else:
            super().__init__({(0, 0, 0, 0): Q(x)} if x else {})

    def __add__(self, other):
        ans = Counter(self)
        ans.update(Poly(other))
        return Poly(ans)

    __radd__ = __add__

    def __neg__(self):
        return Poly({a: -v for a, v in self.items()})

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        ans = defaultdict(Q)
        for a, c in self.items():
            for b, d in Poly(other).items():
                ans[tuple(i+j for i, j in zip(a, b))] += c*d
        return Poly(ans)

    __rmul__ = __mul__

    def __pow__(self, n):
        value = Poly(1)
        for _ in range(n):
            value *= self
        return value

    def normal(self, k):
        return Poly({(a, b, c, 0): d for (a, b, c, j), d in self.items() if j == k})

    def line(self):
        # C=-1, D=v-1, S=-2, p=v-1. Return ascending coefficients in v.
        a = Counter()
        for (i, j, k, l), v in self.items():
            for b in range(j+l+1):
                a[b] += v*(-1)**(i+j+l-b)*(-2)**k*comb(j+l, b)
        return dict(sorted((i, c) for i, c in a.items() if c))


C, D, S, p = (Poly({tuple(int(i == j) for i in range(4)): Q(1)}) for j in range(4))
zero, one = Poly(), Poly(1)
q, r = p+C*S, -S
A = (-C, one, zero, zero, -D, zero, zero, zero, zero)
B = (zero, zero, zero, -q, -r, -one, zero, zero, zero)
unit = (one, zero, zero, zero, one, zero, zero, zero, one)


def times(U, V):
    return tuple(sum((U[i+t]*V[3*t+j] for t in range(3)), zero)
                 for i in (0, 3, 6) for j in range(3))


def add(U, V, c=1):
    return tuple(x+y*c for x, y in zip(U, V))


def comm(U, V):
    return add(times(U, V), times(V, U), -1)


def divide_q(f):
    # Synthetic division by q=p+CS; require no pole even when q=0.
    out = zero
    for j in range(max((a[3] for a in f), default=0), 0, -1):
        partial = f.normal(j)*p**(j-1)
        out += partial
        f -= q*partial
    require(not f, ("remainder", f))
    return out


def generator(n):
    M = (zero,)*9
    for w in product((0, 1), repeat=n):
        c = words.projection(w)*(-1)**sum(w)
        X = unit
        for a in reversed(w):
            X = times(X, B if a else A)
        M = add(M, X, c)
    h = divide_q(-M[3])
    k = q*M[2]+r*M[5]+h*r
    f, g = M[1], M[0]+C*M[1]
    right = (g-C*f, f, zero, zero, g-D*f, zero, zero, zero, k)
    left = add(M, right, -1)
    require(not any(comm(right, A)) and not any(comm(left, B)), ("centralizers", n))
    require(all(left[i] == h*B[i] for i in (0, 1, 3, 4)), ("block", n))
    return k, M[2], left, right


def normal_line(g):
    # C=D=-1, S=-2; p is independent here.
    coeff = Counter()
    for (i, j, k, l), v in g.items():
        coeff[l] += v*(-1)**(i+j)*(-2)**k
    return {i: c for i, c in coeff.items() if c}


def check():
    fields = {i: generator(i) for i in (3, 5, 7, 9)}
    K, L, M, R = [{i: v[j] for i, v in fields.items()} for j in range(4)]
    for i, j in product(fields, repeat=2):
        require(not any(comm(R[i], R[j])), ("right", i, j))
        col = comm(M[i], M[j])
        require(all(not col[x] for x in (0, 1, 3, 4, 6, 7, 8)), ("last column", i, j))
        require(col[2] == K[i]*L[j]-K[j]*L[i], ("corner", i, j))
    H, T = C*D*S, C**2+D**2+S**2-C*D-D*S-S*C
    for i in (3, 5, 7):
        require(K[i].normal(0) == -i*H*T**((i-3)//2), ("cone multiplier", i))
    seed = add(comm(M[9], M[3]), comm(M[7], M[5]), -3)
    delta = seed[2]
    require(delta == Q(691, 144)*p*H*(9*H*T+p*((C+D+S)**3-27*H)), "seed")
    psi = 25*K[3]*K[7]-21*K[5]**2
    require(not psi.normal(0) and psi.normal(1), "simple normal factor")
    for i in fields:
        require(comm(M[i], seed)[2] == K[i]*delta, ("propagation", i))
    lifted = add(tuple(25*x for x in comm(M[7], comm(M[3], seed))),
                 comm(M[5], comm(M[5], seed)), -21)
    require(lifted[2] == delta*psi, "full first block")
    for g, base, tangent, normal in (
            (K[3], 2, -1, (6, 4)), (K[5], 6, -1, (10, 0)),
            (K[7], 18, -1, (14, -16)), (delta, -Q(691, 9), Q(691, 6), (0, Q(691, 4))),
            (psi, 144, -248, (0, -1000))):
        v, x = g.line(), normal_line(g)
        require((v.get(0, 0), v.get(1, 0)) == (base, tangent), "unshifted")
        require((x.get(0, 0), x.get(1, 0)) == normal, "normal")
    print("PASS: 680 regularized words; polynomial identities in C,D,S,p.")
    return K, delta, psi


def multiply(a, b, n):
    c = Counter()
    for i, x in a.items():
        for j, y in b.items():
            if i+j <= n:
                c[i+j] += x*y
    return c


def rank(rows):
    pivots = {}
    for v in rows:
        v = list(map(Q, v))
        for i, t in enumerate(v):
            if t:
                if i not in pivots:
                    pivots[i] = [x/t for x in v]
                    break
                v[i:] = [x-t*y for x, y in zip(v[i:], pivots[i][i:])]
    return len(pivots)


def local_matrix(K, delta, psi, convert, m, a, b):
    out = []
    for i in range(m+1):
        f = convert(delta)
        for g, exponent in ((K[3], a), (K[5], b+2*(m-i)), (psi, i)):
            for _ in range(exponent):
                f = multiply(f, convert(g), m+1)
        out.append(f)
    return out


def cross(K, delta, psi):
    count = 0
    for m in range(8):
        a, b = m % 3, m % 2
        v = local_matrix(K, delta, psi, Poly.line, m, a, b)
        x = local_matrix(K, delta, psi, normal_line, m, a, b)
        for j in range(m+1):
            for s in range(m-j+2):
                r0 = m-j+1-s
                rows = []
                for i in range(j, m+1):
                    require(all(not x[i].get(k, 0) for k in range(i+1)), "annihilator")
                    row = [x[i].get(k, 0) for k in range(j+1, j+s+1)]
                    rows.append(row+[v[i].get(k, 0) for k in range(r0)])
                require(rank(rows) == m-j+1, ("Hermite", m, j, s))
                count += 1
    print("PASS:", count, "mixed jet matrices over Q.")


if __name__ == "__main__":
    cross(*check())
