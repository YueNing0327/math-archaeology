"""Independent word and cut checks of the highest-depth formulas. Standard library."""
from functools import lru_cache
from fractions import Fraction as Q
from math import comb, factorial, prod


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def compositions(n, d):
    if d == 1:
        if n >= 1:
            yield (n,)
        return
    for i in range(1, n-d+2):
        for tail in compositions(n-i, d-1):
            yield (i,)+tail


def encode(indices):
    return tuple(a for k in indices for a in (1,)+(0,)*(k-1))


def cut_once(word, k):
    # A contributing cut at the selected depths must contain exactly one 1.
    framed = (0,)+word+(1,)
    for start in range(len(word)-k+1):
        block = word[start:start+k]
        sign = framed[start+k+1]-framed[start]
        if not sign or sum(block) != 1:
            continue
        j = block.index(1)
        yield word[:start]+word[start+k:], sign*(-1)**j*comb(k-1, j)


@lru_cache(None)
def cut(word, ks, final):
    if not ks:
        return int(word == final)
    return sum(c*cut(short, ks[1:], final) for short, c in cut_once(word, ks[0]))


def verify_orders():
    totals = [0, 0]
    for m in range(2, 22, 2):
        for d in range(1, m//2+1):
            a = encode((1,)*(d-1)+(m+1,))
            b = encode((1,)*(d-2)+(m, 2)) if d >= 2 else None
            h = encode((1,)*d+(m,))
            for parts in compositions(m//2, d):
                ks = tuple(2*j+1 for j in parts)
                value = m*cut(a, ks, ())-(cut(b, ks, ()) if b else 0)
                require(value == (-1)**(d-1)*(ks[-1]-1), ("position", m, d, ks, value))
                totals[0] += 1
            for parts in compositions(m//2-1, d):
                ks = tuple(2*j+1 for j in parts)
                value = -cut(h, ks, (1, 0))
                require(value == (-1)**(d+1), ("momentum", m, d, ks, value))
                totals[1] += 1
    print("PASS: all individual cuts, full sequences for position and first response:", totals)


def verify_variations(m, b, s):
    # Independent test kernel K=log(h), G=exp(s*(y+h/2))*h^m at y=0.
    # h=z/(1+bz), so U_j on exp(s*y)f(b) multiplies by [z^j]exp(s*h).
    # The endpoint formulas give dy=exp(s*(y+h/2))*(m*h^(m+1)-s*h^(m+2)/2)
    # and db=s*exp(s*(y+h/2))*h^m. We do not truncate away higher G terms.
    @lru_cache(None)
    def factor(j, k, rate):
        # [z^j] h^k exp(rate*h).
        if j < k:
            return 0
        return sum(comb(j-1, i-1)*(-b)**(j-i)*rate**(i-k)/factorial(i-k)
                   for i in range(max(1, k), j+1))

    def varied(word):
        a = word[-1]
        dy = m*factor(a, m+1, s/2)-s/2*factor(a, m+2, s/2)
        db = s*factor(a, m, s/2)
        prefix = prod(factor(k, 0, s) for k in word[:-1])
        u, v = dy*prefix, -db*prefix
        if len(word) >= 2:
            # Only one unvaried trailing letter can act nontrivially:
            # U_a y=(-b)^(a-1), and any U_k applied to a function of b gives zero.
            prior = prod(factor(k, 0, s) for k in word[:-2])
            u -= prior*(a-1)*(-b)**(a-2)*s*factor(word[-2], m, s/2)
        return u, v

    for d in range(1, m//2+1):
        for length in (d, d+1):
            pos, mom = {}, {}
            for word in compositions(m+d, length):
                if word[-1] == 1:
                    continue
                a, c = varied(word)
                if a:
                    pos[word] = a
                if c:
                    mom[word] = c
            if length == d:
                target = {(1,)*(d-1)+(m+1,): m*s**(d-1)}
                if d >= 2:
                    target[(1,)*(d-2)+(m, 2)] = -s**(d-1)
                require(pos == target, ("position words", m, d))
            else:
                require(not pos and mom == {(1,)*d+(m,): -s**(d+1)}, ("first response", m, d))


if __name__ == "__main__":
    verify_orders()
    for m in range(2, 14, 2):
        verify_variations(m, Q(-1, 4), Q(5, 3))
        verify_variations(m, Q(3, 7), Q(-3, 2))
    print("PASS: flat-kernel direct variations at two initial points through m=12.")
