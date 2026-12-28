"""Compression of the momentum degree at the Airy kernel and its first variation.

For the proof see ring-pulse-seed.md. No dependencies beyond Python 3.9+.
"""
from collections import Counter
from functools import cache
from itertools import combinations
from math import factorial, prod
import argparse


def require(ok, context):
    if not ok:
        raise ArithmeticError(context)


def q(x, y=1):
    return x*pow(y, -1, P) % P


@cache
def cost(v):
    # Zero means a single exterior tangent of degree 4/3, applied last.
    return (sum(v)+q(4, 3)*v.count(0)) % P


@cache
def rise(v, k):
    return pow(tau, k, P)*prod(range(v, v+k)) % P


@cache
def splits(v):
    if not v:
        return (((), (), 1),)
    c = Counter()
    for a, b, n in splits(v[1:]):
        c[v[:1]+a, b] += n
        c[a, v[:1]+b] += n
    return tuple((a, b, n) for (a, b), n in c.items())


@cache
def jet(v, i):
    """[h^i] at zero of the left-end kernel after the ordered variations v."""
    if i < 2:
        return 0
    if v == (0,):
        return q(rise(q(4, 3), i)-2*rise(q(2, 3), i), factorial(i))
    if not v:
        # log [(1-(1-3h/2)^(2/3))/h] + log(1-3h/2)/6
        s = [1]
        for j in range(1, i+1):
            s.append(s[-1]*q(3*j-2, 2*j+2) % P)
        t = [0]
        for j in range(1, i+1):
            t.append((j*s[j]-sum(t[k]*s[j-k] for k in range(1, j))) % P)
        return q(t[i]-q(tau**i, 6), i)
    if v[-1] == 8:
        return (jet(v[:-1]+(5, 3), i)-jet(v[:-1]+(3, 5), i)) % P
    shift = cost(v)
    return (first(v, i)+sum((-1)**abs(j)*q(rise(j+shift, i-j), factorial(i-j))*first(v, j)
                            for j in range(-v[-1], i+1))) % P


@cache
def regular(v, i):
    # -h times the first partial derivative of K
    if i == 0:
        return int(not v)
    return (i*jet(v, i)-(i-1+cost(v))*tau*jet(v, i-1)) % P


@cache
def power(v, k, i):
    if k == 0:
        return int(not v and not i)
    if k == 1:
        return regular(v, i)
    return sum(n*regular(a, j)*power(b, k-1, i-j)
               for a, b, n in splits(v) for j in range(i+1)) % P


@cache
def first(v, j):
    # Left endpoint contribution from S_g(y,K_y).
    return sum((-1)**k*n*seed(v[-1], a)[k]*power(b, k, j+k)
               for a, b, n in splits(v[:-1]) for k in range(max(0, -j), v[-1]+1)) % P


@cache
def seed(g, v):
    """[b^i] of the small Hamiltonian after variations, in ascending order."""
    if g == 8:
        out = list(seed(3, v+(5,)))+[0, 0, 0, 0]
        for i, x in enumerate(seed(5, v+(3,))):
            out[i] -= x
        for u, w, n in splits(v):
            for i, x in enumerate(seed(5, u)):
                for j, y in enumerate(seed(3, w)):
                    if i+j:
                        out[i+j-1] += tau*n*x*y*((5+cost(u))*j-(3+cost(w))*i)
        require(not any(x % P for x in out[6:]), "A degree")
        return tuple(x % P for x in out[:6])
    a = jet(v, 2)
    c = jet(v, 4) if g == 5 else 0
    m = cost(v)
    a1 = rise(m+2, 1)*a % P
    delta = int(not v)
    if g == 3:
        return (q(3*a1, 2), -2*a % P, 0, q(-delta, 3))
    aa = sum(n*jet(u, 2)*jet(w, 2) for u, w, n in splits(v)) % P
    return ((10*aa*rise(m+4, 1)+q(5*a*rise(m+2, 3), 6)+q(5*c*rise(m+4, 1), 2)) % P,
            (-8*aa-q(9*a*rise(m+2, 2), 4)-4*c) % P,
            q(5*a1, 2), -4*a % P, 0, q(-delta, 5))


@cache
def coordinate(w, v, b):
    """Coefficient b: first apply D_w to position, then apply kernel variations v."""
    if b < 0 or b > sum(w)-len(w)-3*w.count(8):
        return 0
    if len(w) == 1:
        return -(b+1)*seed(w[0], v)[b+1] % P
    g, tail = w[0], w[1:]
    out = coordinate(tail, v+(g,), b)
    for left, right, n in splits(v):
        m, l = g+cost(left), sum(tail)+cost(right)-1
        for i, a in enumerate(seed(g, left)):
            if a:
                j = b+1-i
                out += n*tau*a*(m*j-l*i)*coordinate(tail, right, j)
    return out % P


def lyndon(w):
    return all(w < w[i:] for i in range(1, len(w)))


def bracket(w):
    if len(w) == 1:
        return {w: 1}
    i = next(i for i in range(1, len(w)) if lyndon(w[i:]))
    out = Counter()
    for a, x in bracket(w[:i]).items():
        for b, y in bracket(w[i:]).items():
            out[a+b] += x*y
            out[b+a] -= x*y
    return {k: v for k, v in out.items() if v}


def words(n, m, letter):
    for pos in combinations(range(n+m), n):
        w = tuple(3 if i in pos else letter for i in range(n+m))
        if lyndon(w):
            yield w


def expanded(u):
    """Expand all A as EF-FE BEFORE passing to D, for an independent route."""
    if 8 not in u:
        yield u, 1
        return
    j = u.index(8)
    for suffix, sign in expanded(u[j+1:]):
        yield u[:j]+(3, 5)+suffix, sign
        yield u[:j]+(5, 3)+suffix, -sign


def column(w, labels, direct=False):
    terms = bracket(w)
    if direct:
        entries = Counter()
        for u, x in terms.items():
            for t, y in expanded(u):
                entries[t] += x*y
        terms = {t: y for t, y in entries.items() if y}
    length = len(next(iter(terms)))
    return [(-1)**length*q(sum(x*coordinate(u, v, r-1) for u, x in terms.items()), r) % P
            for r, v in labels]


def determinant(rows):
    rows = [list(row) for row in rows]
    answer = 1
    for j in range(len(rows)):
        k = next((k for k in range(j, len(rows)) if rows[k][j]), None)
        if k is None:
            return 0
        if j != k:
            rows[j], rows[k] = rows[k], rows[j]
            answer = -answer
        answer = answer*rows[j][j] % P
        for t in range(j+1, len(rows)):
            z = q(rows[t][j], rows[j][j])
            rows[t] = [(x-y*z) % P for x, y in zip(rows[t], rows[j])]
    return answer


def check(n, m, letter, d, tangent, expected):
    weight = 3*n+letter*m
    D = 1+2*n+4*m-2*int(letter == 5)
    require(D-1 < 2*(d-1) and D >= d and d % 2, (weight, D, d))
    variants = ((), (0,)) if tangent else ((),)
    labels = [(r, v) for r in range(D, d, -2) for v in variants]+[(d, v) for v in variants]
    pool = list(words(n, m, letter))
    basis = pool[:len(labels)]
    require(len(basis) == len(labels), "too few Lyndon words")
    columns = [column(w, labels) for w in basis]
    matrix = list(zip(*columns))
    result = determinant(matrix)
    print(f"w={weight} D={D} d={d} tangent={tangent} "
          f"words={len(basis)}/{len(pool)} det={result} mod {P}", flush=True)
    require(result and result == expected, (weight, result, expected))
    if tangent:
        minor = determinant([row[:-1] for row in matrix[:-1]])
        require(minor == (409 if P == 1009 else 819), ("21 x 21 minor", minor))
        print(f"89: leading 21 x 21 tangent minor = {minor}", flush=True)
    if weight == 49:
        for row in matrix:
            print(*row)
        require(columns == [column(w, labels, True) for w in basis], "EF expansion disagrees")
        print("49: all 7 x 7 entries agree with direct expansion into E,F.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prime", choices=[1009, 1013], type=int, default=1009)
    P = parser.parse_args().prime
    tau = q(3, 2)
    for n, m, letter, d, tangent, r, s in [
        (4, 3, 5, 11, False, 198, 555),
        (3, 5, 8, 15, False, 545, 47),
        (3, 6, 8, 17, False, 880, 509),
        (3, 10, 8, 25, False, 818, 604),
        (3, 10, 8, 27, True, 351, 457),
    ]:
        check(n, m, letter, d, tangent, r if P == 1009 else s)
