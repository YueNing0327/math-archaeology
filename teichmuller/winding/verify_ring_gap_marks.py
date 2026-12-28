"""Finite tests for the mod-4 edge and boundary tests. Standard library."""
from fractions import Fraction as R
from functools import cache
from math import comb


def require(ok, note):
    if not ok:
        raise ArithmeticError(note)


def add(ans, key, value, modulus):
    new = (ans.get(key, 0)+value) % modulus
    if new:
        ans[key] = new
    else:
        ans.pop(key, None)


def poly_add(f, g, scalar, m):
    h = f.copy()
    for word, c in g.items():
        add(h, word, c*scalar, m)
    return h


def mod(q, m):
    return q.numerator*pow(q.denominator, -1, m) % m


def nu(c):
    return (abs(c) & -abs(c)).bit_length()-1


@cache
def generator(a, m):
    n = a+1
    # True reduced block generator, normalized at x^(2n-1)y.
    out = {}
    for i in range(2*n+1):
        weight = (2**(2*n+1)-1+(-1)**i)*comb(2*n, i)
        coeff = R(weight, 4*n*(2**(2*n)-1))
        require(coeff.denominator % 2, "odd denominator")
        add(out, (i, 2*n-i), mod(coeff, m), m)
    return out


@cache
def block(word, m):
    if len(word) == 1:
        return generator(word[0], m)
    k = len(word)
    output = {}
    for i in range(k+1):
        j = (i+1) % (k+1)
        for omitted, sign in ((j, 1), (i, -1)):
            for tail, t in block(word[1:], m).items():
                for (x, y), coeff in generator(word[0], m).items():
                    p = list(tail)
                    p.insert(omitted, 0)
                    p[i] += x
                    p[j] += y
                    add(output, tuple(p), coeff*t*sign, m)
    return output


def project(word, m, collapsed=0):
    """Use unreduced block lengths, summing BOTH terms in the endpoint factor."""
    output = {}
    k = len(word)
    for row, coeff in block(word, m).items():
        for edge, sign in ((0, 1), (-1, -1)):
            sizes = [i+1 for i in row]
            sizes[edge] += 1
            if sizes[-1] % 2 or any(n % 2 == 0 for n in sizes[:-1]):
                continue
            if sizes[1:1+collapsed] != [1]*collapsed:
                continue
            kept = sizes[:1]+sizes[1+collapsed:]
            if min(kept[:-1]) < 3:
                continue
            powers = tuple((n-3)//2 for n in kept[:-1])+((kept[-1]-2)//2,)
            add(output, powers, sign*coeff, m)
    return output


def ordinary(word, m):
    result = {word[-1:]: 1}
    for a in reversed(word[:-1]):
        new = {}
        for w, c in result.items():
            add(new, (a,)+w, c, m)
            add(new, w+(a,), -c, m)
        result = new
    return result


def gap(p, m):
    out = {}
    for term, c in p.items():
        powers = {(0,)*(len(term)+1): c}
        for i, a in enumerate(term):
            for _ in range(a):
                new = {}
                for key, v in powers.items():
                    for j in (i, i+1):
                        t = list(key)
                        t[j] += 1
                        add(new, tuple(t), v, m)
                powers = new
        out = poly_add(out, powers, 1, m)
    return out


def test_word(word):
    k = len(word)
    coeffs = ordinary(word, 4)
    rhs = gap(coeffs, 4)
    require(not poly_add(project(word, 4), rhs, (-1)**k, 4), ("mod 4 path", word))
    for t in range(1, k):
        m = 2**(t+1)
        prefix = {}
        for w, c in coeffs.items():
            if not any(w[:t]):
                add(prefix, (w[t]+t,)+w[t+1:], c*2**t, m)
        require(project(word, m, t) == gap(prefix, m), ("boundary", word, t))


def shape(k, a, m, real):
    terms = {}
    for j in range(k):
        for i in range(a+1):
            powers = (0,)*j+(i, a-i)+(0,)*(k-1-j)
            if real:
                coef = mod(R(comb(2*a+2, 2*i+1), 2*a+2), m)
            else:
                coef = (-1)**i*comb(a, i)
            add(terms, powers, (-1)**j*comb(k-1, j)*coef, m)
    return terms


def discrepancy(a):
    return min(nu(abs(comb(2*a+2, 2*j+1) - (2*a+2)*(-1)**j*comb(a, j)))-1
               for j in range(1, a)
               if comb(2*a+2, 2*j+1) != (2*a+2)*(-1)**j*comb(a, j))


def pure(k, a):
    v = discrepancy(a)
    require(1 <= v <= 1+nu(a)+nu(a+2) < 2*a+1, ("gap", k, a))
    m = 2**(v+1)
    true = project((0,)*(k-1)+(a,), m)
    real = shape(k, a, m, True)
    require(not poly_add(true, real, -1, m), ("true path", k, a))
    error = poly_add(real, shape(k, a, m, False), -1, m)
    require(error and set(error.values()) == {m//2}, ("valuation", k, a))
    # Restrict all X except the first to a common Z. The resulting
    # polynomial must not agree with its evaluation at (X-Z,0).
    xs = {}
    for key, c in error.items():
        add(xs, key[0], c, m)
    require(xs and a not in xs, ("translation", k, a))



def compositions(n, k):
    if k == 1:
        yield (n,)
        return
    for i in range(n+1):
        for tail in compositions(n-i, k-1):
            yield (i,)+tail


def mobius(n):
    value = 1
    for d in range(2, n+1):
        if n % d == 0:
            n //= d
            value *= -1
            if n % d == 0:
                return 0
    return value


def witt(k, n):
    q, r = divmod(sum(mobius(d)*comb((k+n)//d-1, k//d-1)
                      for d in range(1, k+1) if not (k % d or n % d)), k)
    require(not r, ("Witt", k, n))
    return q


def bound(k, n):
    return witt(k, n), sum((-1)**(n-i)*witt(k, i) for i in range(n+1))


def derivation(row):
    result = set()
    for word in row:
        for i, a in enumerate(word):
            if a % 2:
                result ^= {word[:i]+(a-1,)+word[i+1:]}
    return result


def rank(rows):
    pivots = {}
    for row in rows:
        row = set(row)
        while row:
            p = min(row)
            if p not in pivots:
                pivots[p] = row
                break
            row ^= pivots[p]
    return len(pivots)


def main():
    paths = boundaries = pure_count = ranks = 0
    for k in range(2, 6):
        for n in range(5):
            for word in compositions(n, k):
                test_word(word)
                paths += 1
                boundaries += k-1
        for a in (2, 4, 8):
            pure(k, a)
            pure_count += 1
        block.cache_clear()
    for k in (3, 5, 7):
        for n in range(6):
            rows = [set(ordinary(w, 2)) for w in compositions(n, k)]
            image = [derivation(row) for row in rows]
            require(not any(derivation(row) for row in image), ("square", k, n))
            dim = rank(rows)
            require((dim, dim-rank(image)) == bound(k, n), ("rank", k, n))
            ranks += 1
    for k, n, values in ((5, 8, (99, 59)), (7, 32, (394383, 213872)),
                         (9, 128, (261483550185, 134689090085))):
        require(bound(k, n) == values, ("dimension", k, n))
        print("length", k, "weight", 3*k+2*n, "dimension and bound:", values)
    print("PASS: paths", paths, "boundaries", boundaries, "pure", pure_count, "ranks", ranks)


if __name__ == "__main__":
    main()
