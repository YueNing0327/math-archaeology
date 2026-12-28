"""Clock cut ranks; one-state scaled kernel and two rational interpolations."""
from fractions import Fraction as Q
from functools import lru_cache
from math import prod

from verify_ring_order_rethink import clock_size, finite_sum, power, require, words


@lru_cache(None)
def support(n):
    if n < 2:
        return frozenset()
    return frozenset([n-2] + [k-6+2*x for k in range(2, n-1) for x in support(n-k)])


@lru_cache(None)
def size(n):
    if n < 12:
        return (0, 0, 1, 1, 2, 3, 5, 8, 13, 20, 28, 39)[n]
    return size(n-2)+size(n-3)+5


@lru_cache(None)
def h(n):
    if n < 3:
        return (1, 0, 1)[n]
    return h(n-2)+h(n-3)


def check_sizes():
    for n in range(2, 35):
        require(len(support(n)) == size(n), ("distinct exponents", n))
    for n in range(9, 201):
        require(size(n) == sum(h(i) for i in range(2, n+1))
                + sum(h(i) for i in range(2, n-5))-1, ("two tails", n))
    for w, peak in ((32, 12), (76, 32), (128, 57), (256, 120), (1000, 490)):
        # Once the prefix count is below the peak no later n can improve it.
        maximum = 1
        n = 2
        while (w-n)//2 > maximum:
            maximum = max(maximum, min((w-n)//2, size(n)))
            n += 1
        require(maximum == peak, (w, maximum, peak))
    print("PASS: supports through 34; cumulative counts through 200; five peak values.")


def rank(rows):
    pivots = {}
    for row in rows:
        v = list(row)
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in pivots:
                pivots[i] = [x/v[i] for x in v]
                break
            v = [x-v[i]*y for x, y in zip(v, pivots[i])]
    return len(pivots)


@lru_cache(None)
def gram(q, n, r, s):
    t = Q(2)**((1 << r)+(1 << s))
    return t**(n-2) + sum(t**(j-6)*gram(q, n-j, (r+1) % q, (s+1) % q)
                          for j in range(2, n-1))


def check_cuts():
    count = 0
    for w in range(4, 15):
        for p in range(2, w-1):
            n = w-p
            a, b = list(words(p)), list(words(n))
            for q in sorted({1, 2, 3, clock_size(w)}):
                rows = [[Q(2)**power(x+y, q) for y in b] for x in a]
                actual = rank(rows)
                indices = sorted({len(x) % q for x in a})
                g = [[gram(q, n, i, j) for j in indices] for i in indices]
                require(rank(g) == actual, ("Gram", w, p, q))
                if q >= clock_size(w):
                    require(actual == min(p//2, size(n)), ("cut", w, p, q))
                if p == 2*q and n >= q+3:
                    require(actual == q, ("saturation", w, p, q))
                count += 1
    print("PASS:", count, "actual rational cut matrices vs the cyclic Gram recurrence.")


def c(p):
    return 2*h(p)+3*h(p+1)+4*h(p+2)


def g(p):
    return 8*h(p)+12*h(p+1)+6*h(p+2)


def serial(indices):
    value = p = 0
    for k in indices:
        if k == 3:
            value += h(p+1)
        p += k
    return value


def check_codes():
    for w in range(2, 25):
        seen = []
        for indices in words(w):
            p = tx = ty = 0
            for i, k in enumerate(indices):
                tx += 2-k-2*p*k+4*(i+1 < len(indices))
                ty += k*c(p)
                p += k
            penalty = sum((k-2)*(k-3) for k in indices)
            require(0 <= penalty <= (w-2)*(w-3) and
                    tx+(w-2)**2 == penalty, ("square", indices))
            if not penalty:
                value = serial(indices)
                require(ty == g(w)-g(0)-5*value, ("ordinal", indices))
                seen.append(value)
        require(sorted(seen) == list(range(h(w))), ("bijection", w))
    print("PASS: penalty and consecutive Hoffman numbering through weight 24.")


def transfer(w, n, t, y):
    # Ordered product at one endpoint: scale each incoming degree separately.
    row = [Q(1)]+[Q(0)]*w
    result = Q(0)
    for j in range(1, n+1):
        following = row[:]
        for p, a in enumerate(row):
            if not a or p > w-2:
                continue
            scale = t**(-2*p)*y**c(p)/j
            term = a*scale**2
            for k in range(2, w-p+1):
                if p+k == w:
                    result += term
                else:
                    following[p+k] += t**4*term
                term *= scale/t
        row = following
    return result


def recover(w, n):
    # First extract the constant of the normalized t-polynomial.
    ts = [Q(1, i+2) for i in range((w-2)*(w-3)+1)]
    ys = [Q(1, i+2) for i in range(h(w))]
    weights = [prod(b/(b-a) for b in ts if a != b) for a in ts]
    values = [sum(l*t**((w-2)**2)*transfer(w, n, t, y)
                  for t, l in zip(ts, weights))/y**(g(w)-g(0)) for y in ys]
    # Then interpolate in y^(-5). No word coefficients were used in transfer.
    xs = [y**(-5) for y in ys]
    coefficients = [Q(0)]*h(w)
    for x, value in zip(xs, values):
        basis = [Q(1)]
        for x0 in xs:
            if x != x0:
                basis = [(a-x0*b)/(x-x0)
                         for a, b in zip([Q(0)]+basis, basis+[Q(0)])]
        coefficients = [a+value*b for a, b in zip(coefficients, basis)]
    return coefficients


def check_products():
    for w in range(2, 10):
        coefficients = recover(w, 6)
        for word in words(w):
            if max(word) <= 3:
                require(coefficients[serial(word)] == finite_sum(word, 6),
                        ("two interpolations", word))
    print("PASS: one-state rational products and two interpolation steps through weight 9.")


if __name__ == "__main__":
    check_sizes()
    check_cuts()
    check_codes()
    check_products()
