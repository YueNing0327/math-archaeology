"""Independent highest-depth test for the second critical response; standard library."""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, prod
from verify_ring_pulse_cuts import compositions, cut, encode, require


@lru_cache(None)
def power(j, k, rate, b):
    # [z^j] h^k exp(rate*h), h=z/(1+b*z).
    return sum(comb(j-1, a-1)*(-b)**(j-a)*rate**(a-k)/factorial(a-k)
               for a in range(max(1, k), j+1))


def source_coeff(word, m, b, u, v, r, delay):
    # K=log(h), L=h^2 exp(u*(y+h/2)).
    # J=h^m exp(v*(y+h/2)), I=h^(m+delay) exp(r*(y+h/2)).
    # Evaluate the full product rule at y=0; retain higher terms.
    last = word[-1]
    g = lambda j, k, t: power(j, k, t, b)

    def left(end, rate):
        return prod(g(k, 0, rate) for k in word[:end])

    # Vary the final source directly, then vary its upper endpoint.
    total = left(-1, r)*g(last, m+delay, r/2)
    rate = (u+v)/2
    total += left(-1, u+v)*(
        2*m*g(last, m+2, rate)+(m*u/2-v)*g(last, m+3, rate)
        -u*v/4*g(last, m+4, rate))
    # A trailing unvaried segment is exp(u*y)*f(b); track f and f' exactly.
    f = g(last, 2, u/2)
    fp = -2*g(last, 3, u/2)-u/2*g(last, 4, u/2)
    for i in range(len(word)-2, -1, -1):
        j = word[i]
        if j >= m:
            # Variation of the internal step before evaluation of the segment.
            local = u*f*(m*g(j, m+1, u+v/2)-v/2*g(j, m+2, u+v/2))
            local += v*fp*g(j, m, u+v/2)
            total += left(i, u+v)*local
        factor = g(j, 0, u)
        f, fp = factor*f, factor*fp-u*g(j, 2, u)*f
    return total


def check_source(m, b, u, v, r):
    for d in range(m//2):
        for depth in (d, d+1):
            if depth == 0:
                continue
            # With the delayed source, both top depths vanish even for
            # nonconstant L, i.e. in the presence of background terms.
            for word in compositions(m+d, depth):
                if word[-1] < 2 or max(word) < m:
                    continue
                for shift in (0, 2):
                    val = source_coeff(word, m, b, u, v, r, shift)
                    if depth == d+1:
                        expected = r**d if not shift and word == (1,)*d+(m,) else 0
                        require(val == expected, ("source", word, shift, val))
                    if shift:
                        require(not val, ("delayed", word, shift, val))
        if not d:
            continue
        # Check both final observations independently at every odd-cut order.
        raw = encode((1,)*d+(m,))
        for q in compositions(m//2-1, d):
            ks = tuple(2*j+1 for j in q)
            require(cut(raw, ks, (1, 0)) == (-1)**d, ("Tate", m, d, ks))
        a = encode((1,)*(d-1)+(m+1,))
        bword = encode((1,)*(d-2)+(m, 2)) if d >= 2 else None
        for q in compositions(m//2, d):
            ks = tuple(2*j+1 for j in q)
            val = -2*(m*cut(a, ks, ())-(cut(bword, ks, ()) if bword else 0))
            require(val == 2*(-1)**d*(ks[-1]-1), ("position correction", m, d, ks))


def product_budget():
    count = 0
    for d in range(13):
        for k in range(6):
            for omega in (3, 5, 8, 19):
                for q in range(k+1):
                    for s in range(d+1):
                        for j in range(max(2, q*omega+3*s), q*omega+3*d+12):
                            maximum = d+1-(j-q*omega)-(2 if q else 0)
                            require(maximum < d-s, ("product", d, k, omega, q, s, j))
                            count += 1
    print("PASS:", count, "product allocations, including all Y cuts on other factors.")


if __name__ == "__main__":
    for m in range(2, 16, 2):
        for b, u in ((Q(-1, 4), Q(10, 3)), (Q(1, 3), Q(-2, 3))):
            check_source(m, b, u, Q(3, 2), Q(7, 4))
    print("PASS: both response branches at two different backgrounds through m=14.")
    product_budget()
