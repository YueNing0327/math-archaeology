"""Parity, graded Hoffman readout and Lyndon counts; standard library only."""
from functools import lru_cache
from itertools import product
from math import comb, gcd

from verify_ring_slope_upper import dimensions, require


def toggle(s, v):
    if v in s:
        s.remove(v)
    else:
        s.add(v)


@lru_cache(None)
def generator(n):
    q = 2**(2*n+1)-1
    den = 4*(n & -n)
    terms = set()
    for a in range(2*n+1):
        v, r = divmod((q+(-1)**a)*comb(2*n, a), den)
        require(not r, ("integrality", n, a))
        if v % 2:
            terms.add((a, 2*n-a))
    require(terms == {(2*i+1, 2*n-2*i-1) for i in range(n) if comb(n-1, i) % 2},
            ("parity", n))
    return terms


@lru_cache(None)
def block(word):
    if len(word) == 1:
        return generator(word[0]+1)
    k = len(word)
    output = set()
    for i in range(k+1):
        j = (i+1) % (k+1)
        for omitted in [i, j]:
            for tail in block(word[1:]):
                for x, y in generator(word[0]+1):
                    p = list(tail)
                    p.insert(omitted, 0)
                    p[i] += x
                    p[j] += y
                    toggle(output, tuple(p))
    return output


def level_readout(word):
    # Directly restore the endpoint factor in the unreduced polynomial.
    out = set()
    for row in block(word):
        require(any(x % 2 for x in row), ("even component", word))
        for edge in [0, -1]:
            lengths = [x+1 for x in row]
            lengths[edge] += 1
            if lengths[-1] % 2 == 0 and all(x % 2 for x in lengths[:-1]):
                require(min(lengths[:-1]) >= 3 and lengths[-1] >= 2, "forced positions")
                toggle(out, tuple((x-3)//2 for x in lengths[:-1])+((lengths[-1]-2)//2,))
    return out


def ordinary(word):
    out = {word[-1:]}
    for x in reversed(word[:-1]):
        out = {w+(x,) for w in out} ^ {(x,)+w for w in out}
    return out


def check_mapping(word):
    # Evaluate X_i = Y_{i+1}+...+Y_k literally in the polynomial ring mod 2.
    k = len(word)
    actual = set()
    for powers in level_readout(word):
        if powers[-1]:
            continue
        terms = {(0,)*k}
        for i, power in enumerate(powers[:-1]):
            for _ in range(power):
                nxt = set()
                for u in terms:
                    for j in range(i, k):
                        toggle(nxt, u[:j]+(u[j]+1,)+u[j+1:])
                terms = nxt
        actual ^= terms
    require(actual == ordinary(word), ("path identity", word))


@lru_cache(None)
def mobius(n):
    return 1 if n == 1 else -sum(mobius(d) for d in range(1, n) if not n % d)


def count(s, b, e):
    k = s+b
    g = gcd(s, b, e)
    q = sum(mobius(d)*comb(k//d, b//d)*comb((s+e)//d-1, e//d)
            for d in range(1, g+1) if not g % d)
    require(q >= 0 and q % k == 0, ("Lyndon", s, b, e))
    return q//k


def cap(w, r):
    total = 0
    for s in range(max(1, r+1), w//5+1):
        for b in range((w-5*s)//3+1):
            rest = w-5*s-3*b
            if rest % 2 == 0 and s+b > 1:
                total += count(s, b, rest//2)
    return total


def check_counts():
    dims = dimensions(90)
    for w in range(3, 91):
        require(cap(w, 0) == dims[w]-w % 2, ("primitive dimension", w))
        require(not cap(w, max(1, (w-2)//5)), ("endpoint budget", w))
    for r in range(1, 100):
        require(cap(5*r+7, r) == 1, ("first blocked word", r))
    require(5**250*1000**250 < 1043**250*2976**49, "exponential estimate")
    for w, target in zip((76, 128, 211, 219, 227, 425, 500), (0, 0, 0, 22, 1, 84, 99)):
        r = 49*w//250
        require(cap(w, r) == target, ("table", w, r))
    print("PASS: graded dimensions, all table entries and exponential bound.")


if __name__ == "__main__":
    for n in range(1, 65):
        generator(n)
    tests = 0
    for k in range(1, 7):
        for word in product(range((20-3*k)//2+1), repeat=k):
            if 3*k+2*sum(word) <= 20:
                check_mapping(word)
                tests += 1
    print("PASS: normalized generators through 129 and", tests, "literal block brackets.")
    check_counts()
