"""Obstructions to a balanced two-line substitution, with or without a
momentum coboundary. All modular calculations certify characteristic-zero
nonvanishing via explicit degree bounds. Standard library only.
"""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, isqrt, prod

from verify_ring_edge_depth_finite import bits, delta, extend, require, span

P = 1009


@lru_cache(None)
def increment(a, n):
    """[s^n] of the a-th power of the momentum increment divided by V."""
    if not a:
        return int(not n)
    return sum(-i*comb(2*i+2, i+1)*pow(4, -i-1, P)*increment(a-1, n-i)
               for i in range(1, n+1)) % P


@lru_cache(None)
def kernel(a, n, exponent):
    """Extra factor (1-s)^(-exponent/2)."""
    b, ans = 1, 0
    for j in range(n+1):
        ans += increment(a, n-j)*b
        b = b*(exponent+2*j)*pow(2*(j+1), -1, P) % P
    return ans % P


@lru_cache(None)
def column(k, r, a, j):
    # U_k applied to p^a V^(r-a) R T^j.
    out = defaultdict(int)
    for l in range(min(k, a)+1):
        for m in range(k-l+1):
            factor = comb(a, l)*comb(m+3+j, m)
            for i in range(max(1, l+m), k+1):
                c = kernel(l, i-m, 3*(r-a)-4-2*j)
                out[a-l+k-i, j+m] += c*factor*comb(k-1, i-1)*(-1)**(k-i)
    return [(idx, v % P) for idx, v in out.items() if v % P]


def transform(k, r, terms):
    if not r:
        return {(k-i, i-2): (i-1)*(-1)**(k-i)*comb(k-1, i-1) % P
                for i in range(2, k+1)}
    ans = defaultdict(int)
    for (a, j), c in terms.items():
        if c % P:
            for key, v in column(k, r, a, j):
                ans[key] += v*c
    return {key: v % P for key, v in ans.items() if v % P}


@lru_cache(None)
def suffix(mask):
    if not mask:
        return {}
    top = mask.bit_length()
    rest = mask ^ (1 << (top-1))
    r = rest.bit_length()
    return transform(top-r, r, suffix(rest))


def combine(target, row, c=1):
    if c % P:
        for key, value in row.items():
            target[key] += c*value


def evaluate(n, table):
    # Split at the only block crossing the middle letter.
    middle = n//2
    bags = {}
    for l in range(middle+1):
        for prefix in range(1 << (l-1), 1 << l) if l else [0]:
            bag = defaultdict(int)
            for r in range(n-middle):
                if r == 1:
                    continue
                k = n-l-r
                idx = (prefix << (n-l)) | (1 << (n-l-1))
                if not r:
                    if k >= 2:
                        combine(bag, transform(k, 0, {}), table[idx])
                else:
                    acc = defaultdict(int)
                    for s in range(1 << (r-1), 1 << r, 2):
                        combine(acc, suffix(s), table[idx+s])
                    combine(bag, transform(k, r, acc))
            bags[prefix] = bag
    for mask in sorted(bags, reverse=True):
        if mask:
            k = (mask & -mask).bit_length()
            combine(bags[mask >> k], transform(k, n-mask.bit_length(), bags[mask]))
    return {key: v % P for key, v in bags[0].items() if v % P}


def coboundary(g):
    b = defaultdict(int)
    for (a, j), v in g.items():
        b[a] -= v*comb(2*j+6, j+3)*pow(4, -j-3, P)*pow(2, -1, P)
    return {a: c % P for a, c in b.items() if c % P}


def wedge(g, h):
    b, c = coboundary(g), coboundary(h)
    out = defaultdict(int)
    for (a, j), v in g.items():
        for l, x in c.items():
            out[a+l, j] += v*x
    for (a, j), v in h.items():
        for l, x in b.items():
            out[a+l, j] -= v*x
    return {a: c % P for a, c in out.items() if c % P}


def determinant(rows):
    n, ans = len(rows), 1
    for j in range(n):
        i = next((i for i in range(j, n) if rows[i][j] % P), None)
        if i is None:
            return 0
        if i != j:
            rows[i], rows[j] = rows[j], rows[i]
            ans = -ans
        c = rows[j][j] % P
        ans = ans*c % P
        q = pow(c, -1, P)
        for i in range(j+1, n):
            b = rows[i][j]*q % P
            if b:
                for k in range(j+1, n):
                    rows[i][k] = (rows[i][k]-b*rows[j][k]) % P
    return ans % P


def resultant(f, g):
    # Always keep the nominal degrees, even when substitution drops degree.
    m, n = len(f)-1, len(g)-1
    a = [[0]*i+f+[0]*(n-1-i) for i in range(n)]
    a += [[0]*i+g+[0]*(m-1-i) for i in range(m)]
    return determinant(a)


def trim(f):
    while f and not f[-1]:
        f.pop()
    return f


def gcd(f, g):
    while g:
        a = f[:]
        while len(a) >= len(g):
            c = a[-1]*pow(g[-1], -1, P) % P
            for i in range(len(g)):
                a[i-len(g)] = (a[i-len(g)]-c*g[i]) % P
            trim(a)
        f, g = g, a
    return [v*pow(f[-1], -1, P) % P for v in f] if f else []


def interpolate(vals):
    out, base = [0]*len(vals), [1]
    while vals:
        for i, b in enumerate(base):
            out[i] = (out[i]+vals[0]*b) % P
        j = len(base)-1
        base = [(x-j*y)*pow(j+1, -1, P) % P for x, y in zip([0]+base, base+[0])]
        vals = [(x-y) % P for y, x in zip(vals, vals[1:])]
    return trim(out)


def insert(f, t, degree):
    row = [0]*(degree+1)
    for (i, j), x in f.items():
        row[i] = (row[i]+x*pow(t, j, P)) % P
    return row


def eliminate(f, g, m, n, h, k, u, v):
    # [p^i]f has t-degree <= h-max(i-u,0), similarly g with k,v.
    for data, degree, height, plateau in ((f, m, h, u), (g, n, k, v)):
        require(all(i <= degree and j <= height-max(0, i-plateau) for i, j in data),
                "Newton polygon")
    bound = n*h+m*k-(m-u)*(n-v)
    require(bound+2 < P, "interpolation nodes")

    def at(t):
        return resultant(insert(f, t, m), insert(g, t, n))

    res = interpolate([at(t) for t in range(bound+1)])
    require(len(res) == bound+1, ("degree drop", bound))
    for t in (bound+1, P-1):
        require(sum(c*pow(t, i, P) for i, c in enumerate(res)) % P == at(t), "value")
    print("Resultant degree and leading residue:", bound, res[-1])
    return res


def reduce_rational(v):
    return v.numerator*pow(v.denominator, -1, P) % P


def check_base(f, table):
    import verify_ring_edge_jets as jets
    from verify_ring_ceiling_action import scaled_profile, polynomials, at

    def reader(word):
        return Q(table[bits(span.encode(word))])

    # Independent symbolic gap recurrence at p=-1/2, all auxiliary powers.
    x = [Q(comb(2*i, i), 4**i) for i in range(13)]
    gaps = jets.generate(12, reader=reader, check_primitive=True)[1:]
    for j, row in enumerate(gaps):
        value = sum(c*prod(x[i] for i in mono) for mono, c in row.items())
        exact = sum(c*Q(-1, 2)**i for (i, t), c in f.items() if t == j)
        require(reduce_rational(value) == reduce_rational(exact), ("gap", j))
    # All initial offsets at the actual t=1. Check the momentum row too.
    p, v, z = scaled_profile(polynomials(12, table), 12, Q(3, 2))[0]
    b = coboundary(f)
    a = insert(f, 1, 7)
    for i in range(12):
        require(reduce_rational(z[i]) == (a[i] if i < len(a) else 0), ("pole one", i))
        require(reduce_rational(p[i]+v[i]*Q(1, 4)) == b.get(i, 0), ("momentum", i))
    require(at(z, Q(-1, 4))/288 == Q(-11445845854395, 16384), "centered probe")
    print("PASS: weight 12, both entire slices and the momentum variation.")


def endpoints(g, w):
    """Independent checks of the three endpoint combinations."""
    m = 2*w//3-1
    b = coboundary(g)
    v = [0]*(m+1)
    for i in range(m, 0, -1):
        # B=r+(p+1/4)*v, r'= -w*v.
        v[i-1] = (-i*(b.get(i, 0)-v[i]*pow(4, -1, P))*pow(w-i, -1, P)) % P
    c = [x*2*pow(3, -1, P) % P for x in v[:-1]]
    a = [(2*b.get(i, 0)+x*pow(2, -1, P)) % P for i, x in enumerate(v)]
    z = g.copy()
    for i, val in enumerate(c):
        z[i, 0] = (z.get((i, 0), 0)-2*val) % P
    return c, a, z


def check_endpoints(rows):
    data = [endpoints(g, 12+3*i) for i, g in enumerate(rows[:3])]
    for i, label in enumerate(("first point", "first response")):
        value = resultant(data[0][i], data[1][i])
        require(value, label)
        print("Univariate resultant,", label, value)
    z = [row[2] for row in data]
    a = eliminate(z[0], z[1], 7, 9, 10, 13, 0, 0)
    b = eliminate(z[0], z[2], 7, 11, 10, 16, 0, 0)
    require(gcd(a, b) == [1], "second response")
    print("PASS: each endpoint separately.")


def main():
    global P
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--prime", type=int, default=1009)
    opt = parser.parse_args()
    P = opt.prime
    require(P > 560 and all(P % j for j in range(2, isqrt(P)+1)), "prime")
    table = delta()
    rows = []
    for weight in (12, 15, 18, 21):
        if weight > 12:
            table = extend(table, weight-3, weight == 21)
        row = evaluate(weight, table)
        deg = 2*(weight//3)-1
        require(max(i for i, j in row) == deg and
                max(i+j for i, j in row) == weight-2, "pilot degrees")
        if weight == 12:
            check_base(row, table)
        rows.append(row)
    check_endpoints(rows)
    a = eliminate(rows[0], rows[1], 7, 9, 10, 13, 0, 0)
    b = eliminate(rows[0], rows[2], 7, 11, 10, 16, 0, 0)
    require(gcd(a, b) == [1], "pure probes")
    print("PASS: no simultaneous roots for the three pure gap probes.")
    res = []
    for i, j, k, l in ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)):
        f, g = wedge(rows[i], rows[j]), wedge(rows[k], rows[l])
        res.append(eliminate(f, g, 14+2*(i+j), 14+2*(k+l), 10+3*j, 10+3*l,
                             7+2*i, 7+2*k))
    require(gcd(gcd(res[0], res[1]), res[2]) == [1], "adjusted probes")
    print("PASS: no simultaneous roots even after adding an arbitrary momentum increment.")


if __name__ == "__main__":
    main()
