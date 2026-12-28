"""Exact tests of the power-profile reduction. Python standard library."""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb

from verify_ring_edge_depth_finite import delta, extend, readings, require, small_bracket
from verify_ring_slope_more import polynomials


def rising(x, n):
    """[z^n] (1-z)^(-x), integral binomial when x is integral."""
    if int(x) == x:
        m = int(x)
        return comb(m+n-1, n) if m > 0 else (-1)**n*comb(-m, n)
    a = Q(1)
    for k in range(n):
        a *= (x+k)/(k+1)
    return a


def times(a, b, size):
    return [sum(a[k]*b[n-k] for k in range(n+1)) for n in range(size)]


def shift(poly, offset):
    return [sum(c*comb(i, j)*offset**(i-j) for i, c in enumerate(poly) if i >= j)
            for j in range(len(poly))]


def at(poly, point):
    return sum(c*point**j for j, c in enumerate(poly))


def at_derivative(poly, point):
    return at([i*x for i, x in enumerate(poly) if i], point)


def scaled_profile(cuts, w, tau):
    """Return P(0) on p, V and the b-source, at V=1 and p free."""
    g = [rising(tau, i) for i in range(w+2)]
    inc = [g[i+1]-tau*g[i] for i in range(w+1)]
    jumps = [[1]+[0]*w]
    for _ in range(w):
        jumps.append(times(jumps[-1], inc, w+1))

    @lru_cache(None)
    def transition(k, l, exponent):
        ordinary = [rising(exponent, i) for i in range(k+1)]
        row = [0]*(l+k)
        for a in range(min(k, l)+1):
            col = times(ordinary, jumps[a], k+1)
            for i in range(max(1, a), k+1):
                row[l-a+k-i] += col[i]*comb(l, a)*comb(k-1, i-1)*(-1)**(k-i)
        return row

    @lru_cache(None)
    def apply(word, tag):
        k, rest = word[0], word[1:]
        if not rest:
            raw = (inc, g, list(range(-1, k)))[tag]
            return [raw[k-j]*comb(k-1, j)*(-1)**j for j in range(k)]
        r = sum(rest)
        result = [0]*(r+k)
        for l, x in enumerate(apply(rest, tag)):
            if not x:
                continue
            exponent = tau*(r-l)+(2 if tag == 2 else tau)
            for i, value in enumerate(transition(k, l, exponent)):
                result[i] += x*value
        return result

    values = []
    for side in cuts:
        row = [[0]*w for _ in range(3)]
        for word, c in side[0].items():
            for tag in range(3):
                for i, x in enumerate(apply(word, tag)):
                    row[tag][i] += c*x
        values.append(row)
    apply.cache_clear()
    transition.cache_clear()
    return values


def q_shift(poly, exponent):
    """Polynomial part after multiplication by ((y+1/2)/(y-1/2))^exponent."""
    n = len(poly)
    inv = [rising(exponent, i)*Q(1, 2)**i for i in range(n)]
    data = [rising(-exponent, i)*Q(-1, 2)**i for i in range(n)]
    return times(times(inv, data, n), poly[::-1], n)[::-1]


def check(cuts, w, d, tau):
    m = w-d
    (a, b, c), (ap, bp, cp) = scaled_profile(cuts, w, tau)
    r = [x-y for x, y in zip(a, [0]+b)]+[-b[-1]]
    require(all(w*b[j]+(j+1)*r[j+1] == 0 for j in range(w)), "Hamiltonian")
    require(not any(r[m:]) and not any(c[m:]), ("degree", w, tau))
    require(bp == [(-1)**i*x for i, x in enumerate(shift(b, 1-tau))], "involution V")
    require(cp == [-(-1)**i*x for i, x in enumerate(shift(c, 1-tau))], "involution Z")
    rp = [x-y for x, y in zip(ap, [0]+bp)]+[-bp[-1]]
    require(rp == [-(-1)**i*x for i, x in enumerate(shift(r, 1-tau))], "involution W")
    y = Q(1, 2)-tau
    S = q_shift(shift(r, y), Q(tau*w, 2))
    require(not any(S[::2]), ("odd", w, tau, S))
    require(q_shift(S, -Q(tau*w, 2)) == shift(r, y), "reconstruction")
    if tau:
        z = q_shift(shift(c, y), Q(tau*w, 2)+1)
        # Reflected base profiles, multiplied by (y-1/2)^(-2) or (-3).
        tneg = [(-1)**i*x for i, x in enumerate(shift(b, y))]
        rneg = [(-1)**i*x for i, x in enumerate(shift(r, y))]
        def divide(p, k):
            inv = [0]*k+[rising(k, i)*Q(1, 2)**i for i in range(w-k+1)]
            return times(p[::-1], inv, len(p))[::-1][:w]
        source = [Q(2, tau)*u+2*v for u, v in zip(divide(tneg, 2), divide(rneg, 3))]
        correction = q_shift(source, -Q(tau*w, 2)-1)
        require(correction == [(1+(-1)**i)*a for i, a in enumerate(z)],
                ("source correction", w, tau, correction, z))
    if tau == Q(1, w):
        require(at(r, 1-tau) == 0, "reciprocal-weight zero")
    return S, r, c


def check_variation(w, table, z):
    """Perturb q(y) by q^3/(1-q); compare the source derivative at p=-1/2."""
    from math import prod
    import verify_ring_edge_jets as jets
    from verify_ring_edge_depth_finite import bits, span
    def reader(word):
        return Q(table[bits(span.encode(word))])
    row = jets.generate(w, reader=reader, check_primitive=True)[0]
    f = [rising(Q(1, 2), i) for i in range(w)]
    # f_epsilon = f + epsilon*(h' f - h f') with h=q^3+q^4+...
    variation = [sum((2*j-i-1)*f[i+1-j] for j in range(3, i+2))
                 for i in range(w)]
    derivative = sum(c*sum(variation[i]*prod(f[j] for j in mono[:a]+mono[a+1:])
                           for a, i in enumerate(mono))
                     for mono, c in row.items())
    require(2*derivative == at_derivative(z, Q(-1, 2)),
            ("variation", w, derivative, at_derivative(z, Q(-1, 2))))


def main():
    for w, d in [(8, 2), (10, 2), (11, 3), (12, 4)]:
        if w == 12:
            table = delta()
        elif w == 10:
            table = [18*x for x in small_bracket(7, 3)]
        else:
            table = [16*x for x in small_bracket(5, 3)]
            if w == 11:
                table = extend(table, 8)
        cuts = polynomials(w, table)
        vals = [check(cuts, w, d, t)[0] for t in range(w+2)]
        for i in range(1, w+1, 2):
            # Newton interpolation followed by the exact change to monomials.
            row = [v[i] for v in vals]
            basis, out = [Q(1)], [Q(0)]*len(row)
            for j in range(len(row)):
                for k, c in enumerate(basis):
                    out[k] += c*row[0]
                row = [v-u for u, v in zip(row, row[1:])]
                basis = [(a-j*b)/(j+1) for a, b in zip([0]+basis, basis+[0])]
            require(not any(out[:d]) and not any(out[w+2-i:]), ("degree in tau", i))
            require(not any(out[1-w%2::2]), "parity")
            require(at(out, 1) == at(out, -1) == 0, "two flat inputs")
        check(cuts, w, d, Q(1, w))
        _, r, z = check(cuts, w, d, Q(3, 2))
        if w <= 10:
            check_variation(w, table, z)
        y = Q(-1, 2)
        base = -at_derivative(r, y)/w
        f = Q(2, 3)**w
        actual = tuple(t/288 for t in (Q(2, 3)*base, 2*at(r, y)*f,
                                       f*(at(z, y)-Q(4, 3)*base)))
        require(actual == readings(w, table), ("original", w, actual))
        print("PASS: weight", w, "depth", d, "profile and independent transfer.")


if __name__ == "__main__":
    main()
