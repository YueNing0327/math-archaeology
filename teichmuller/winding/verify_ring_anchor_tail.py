"""Exact finite test of the anchor reversion, flow and branch map.

All [z^v]F_j and [z^v]G_{j,u} are independent commuting indeterminates.
At positive weight n we remove e^n, leaving a series in z=e^2. No external
packages or data files. Run python -B [-O] verify_ring_anchor_tail.py.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, prod


def require(test, context):
    if not test:
        raise ArithmeticError(context)


WEIGHT, ORDER = 8, 5
DEPTH = WEIGHT // 2
RHO = Q(3, 2)  # sigma^{-1}
ZERO = (Q(0),)*(ORDER+1)
ONE = (Q(1),) + ZERO[1:]


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def scale(a, scalar):
    return tuple(scalar*x for x in a)


def shift(a, v):
    return ZERO[:v] + a[:ORDER+1-v]


def mul(a, b):
    out = list(ZERO)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b[:ORDER+1-i]):
                if y:
                    out[i+j] += x*y
    return tuple(out)


def linear(a, m):
    """(m + 2 theta)a."""
    return tuple((m+2*i)*x for i, x in enumerate(a))


@lru_cache(None)
def power(a, exponent):
    # Differentiate g=a^exponent and solve a g' = exponent a' g.
    require(a[0] == 1, "unit series")
    out = [Q(1)]
    for n in range(1, ORDER+1):
        out.append(sum(((exponent+1)*i-n)*a[i]*out[n-i] for i in range(1, n+1))/n)
    return tuple(out)


def raw_sequences(limit):
    h, r = [Q(1)], [Q(1)]
    for j in range(1, limit+1):
        h.append(h[-1]*Q((6*j-5)*(6*j-3)*(6*j-1), 24*j))
        r.append(r[-1]*Q(2*(3*j)*(3*j-1)*(3*j-2), 6*j+1))
    return tuple(h), tuple(r)


MAX_MOMENT = WEIGHT+1+DEPTH
AIRY, RESPONSE = raw_sequences(ORDER+MAX_MOMENT)
S = AIRY[:ORDER+1]
PHI = tuple(v/(1-2*j) for j, v in enumerate(power(S, -1)))


def moments():
    """Reduce theta^i R to 1,R,theta R,theta^2 R before the replacement.

    (3 theta+1/2) R = 1/2 + z(3 theta+3)(3 theta+2)(3 theta+1)R.
    Keys (d,k) mean z^d theta^k R; k=-1 denotes a bare Laurent monomial.
    The latter is killed, not sent to the constant term of S.
    """
    third = {(-1, -1): -Q(1, 54), (-1, 0): Q(1, 54), (0, 0): -Q(2, 9),
             (-1, 1): Q(1, 9), (0, 1): -Q(11, 9), (0, 2): -2}
    states = {(0, 0): Q(1)}
    actual, replaced = [], []
    for i in range(MAX_MOMENT+1):
        values = []
        for transfer in (False, True):
            row = []
            for j in range(-MAX_MOMENT, ORDER+1):
                total = Q(0)
                for (d, k), factor in states.items():
                    n = j-d
                    if k < 0:
                        if not transfer and n == 0:
                            total += factor
                    elif n >= 0:
                        if transfer:
                            total += factor*AIRY[n]*(n-Q(1, 6))**k
                        else:
                            total += factor*RESPONSE[n]*n**k
                wanted = (0 if j < 0 else AIRY[j]*(j-Q(1, 6))**i
                          if transfer else RESPONSE[j]*j**i)
                require(total == wanted, ("Laurent reduction", i, j, transfer))
                if j >= 0:
                    row.append(total)
            values.append(tuple(row))
        actual.append(values[0])
        replaced.append(values[1])
        new = defaultdict(Q)
        for (d, k), factor in states.items():
            new[d, k] += d*factor
            if k == 2:
                for (e, t), c in third.items():
                    new[d+e, t] += factor*c
            elif k >= 0:
                new[d, k+1] += factor
        states = {key: x for key, x in new.items() if x}
    return actual, replaced


# Sparse polynomials in F. Each monomial is a sorted tuple of (j,v) markers.
@lru_cache(None)
def degree(key):
    return sum(j for j, _ in key), sum(v for _, v in key)


def collect(out, key, value):
    value = add(out.get(key, ZERO), value)
    if any(value):
        out[key] = value
    elif key in out:
        del out[key]


def times(a, b):
    out = {}
    for left, u in a.items():
        w, r = degree(left)
        for right, v in b.items():
            t, s = degree(right)
            if w+t <= WEIGHT and r+s <= ORDER:
                collect(out, tuple(sorted(left+right)), mul(u, v))
    return out


def compose(coeff, powers, max_weight=WEIGHT, max_shift=ORDER):
    out = {}
    for row, value in zip(coeff, powers):
        for key, a in value.items():
            w, r = degree(key)
            if w <= max_weight and r <= max_shift:
                collect(out, key, mul(a, row))
    return out


@lru_cache(None)
def flow(m, a):
    """Taylor coefficients of s(lambda)^m a(z s(lambda)^2)."""
    out = [a]
    for i in range(DEPTH):
        out.append(scale(mul(S, linear(out[-1], m+i)), Q(1, i+1)))
    return tuple(out)


def solve_flow():
    # Verify the velocity in the independent variable lambda.
    s = flow(1, ONE)
    powers = [(ONE,) + (ZERO,)*DEPTH]
    for k in range(2*ORDER+2):
        last = powers[-1]
        row = []
        for j in range(DEPTH+1):
            coeff = ZERO
            for i in range(j+1):
                coeff = add(coeff, mul(last[i], s[j-i]))
            row.append(coeff)
        powers.append(tuple(row))
    for j in range(DEPTH):
        rhs = ZERO
        for i, h in enumerate(S):
            rhs = add(rhs, scale(shift(powers[2+2*i][j], i), h))
        require(rhs == scale(s[j+1], j+1), ("velocity", j))

    # Picard iteration in positive F weight, retaining mixed products.
    lam = {}
    for step in range(DEPTH+1):
        powers = [{(): ONE}]
        for _ in range(DEPTH):
            powers.append(times(powers[-1], lam))
        update = {}
        for j in range(2, WEIGHT+1):
            for v in range(ORDER+1):
                term = compose(flow(j-1+2*v, ONE), powers, WEIGHT-j, ORDER-v)
                for key, value in term.items():
                    collect(update, tuple(sorted(key+((j, v),))), scale(shift(value, v), -RHO))
        if step == DEPTH:
            require(update == lam, "fixed point")
        lam = update
    ratio = compose(s, powers)

    # Check Phi(e s)=s phi(z) by substitution, not by differentiating phi.
    ordinary = [{(): ONE}]
    for i in range(WEIGHT+2*ORDER):
        ordinary.append(times(ordinary[-1], ratio))
    residual = {key: scale(mul(val, PHI), -1) for key, val in ratio.items()}
    for v, scalar in enumerate(PHI):
        for key, value in ordinary[2*v].items():
            collect(residual, key, scale(shift(value, v), scalar))
        for j in range(2, WEIGHT+1):
            for key, value in ordinary[j+2*v].items():
                w, r = degree(key)
                if w+j <= WEIGHT and r+v <= ORDER:
                    collect(residual, tuple(sorted(key+((j, v),))), scale(shift(value, v), -RHO))
    require(not residual, "implicit equation")
    print("PASS: lambda velocity, fixed point and Phi(e s)=s phi(z).")
    return powers


def marker_keys(prefix=(), start=(2, 0)):
    """All markers independently of what survived the flow calculation."""
    yield prefix
    w, r = degree(prefix)
    for j in range(start[0], WEIGHT-w+1):
        for v in range(start[1] if j == start[0] else 0, ORDER-r+1):
            yield from marker_keys(prefix+((j, v),), (j, v))


def branch(j, u, alpha):
    # j=0 means the input with no G; otherwise strip the prefactor e^j z^v.
    factor = ONE if not j else power(S, u+2)
    t = u+3 if j else 1
    if alpha == 1:
        h = tuple(AIRY[i]*prod(3*i+Q(1, 2)+k for k in range(t))
                  / (2*factorial(t)) for i in range(ORDER+1))
    else:
        h = tuple(RESPONSE[i]*comb(3*i+t, t) for i in range(ORDER+1))
    return mul(factor, h)


@lru_cache(None)
def lagrange(alpha, n, count, offset, derivative):
    """Direct reversion e'=t Phi(e'), followed by t=e/phi(z).

    Positive F weights plus the optional G weight total n; offset is the
    sum of their z-indices. Divide later by factorials of repeated F markers.
    """
    result = ZERO
    for k in range(offset, ORDER+1):
        m = n+2*k
        exponent = m+alpha
        fall = prod(exponent-i for i in range(count))
        inner = mul(derivative, power(PHI, exponent-count))[k-offset]
        coeff = (-RHO)**count*fall*inner/exponent
        result = add(result, scale(shift(power(PHI, -exponent), k), coeff))
    return result


def symbolic_b(j, u, v, tables):
    """Propagate the entire coefficient polynomial in theta^i R.

    Only the R factor carries the shift by -1/6. Derivatives hitting S or
    any coefficient of the change of variables remain unshifted.
    """
    t = u+3 if j else 1
    poly = [ONE if not j else power(S, u+2)]
    for k in range(1, t+1):
        out = [ZERO]*(len(poly)+1)
        for i, row in enumerate(poly):
            out[i] = add(out[i], row)
            out[i+1] = add(out[i+1], scale(row, Q(3, k)))
        poly = out
    result = [[], []]
    m = Q(4, 3)+j+2*v
    for h in range(DEPTH+1):
        for rows, table in zip(result, tables):
            total = ZERO
            for i, a in enumerate(poly):
                total = add(total, mul(a, table[i]))
            rows.append(shift(total, v))
        out = [ZERO]*(len(poly)+1)
        for i, a in enumerate(poly):
            out[i] = add(out[i], scale(mul(S, linear(a, m+h)), Q(1, h+1)))
            out[i+1] = add(out[i+1], scale(mul(S, a), Q(2, h+1)))
        poly = out
    return result


def main():
    tables = moments()
    powers = solve_flow()
    keys = list(marker_keys())
    counts = Counter()
    seen = set()
    for j in [0]+list(range(2, WEIGHT+1)):
        # A response is affine in G, so the constant and every linear G
        # coefficient test all G simultaneously, including all F*G terms.
        for u in range(j-1 if j else 1):
            for v in range(ORDER+1 if j else 1):
                fa = branch(j, u, 1)
                fb = branch(j, u, Q(4, 3))
                series = [tuple(shift(a, v) for a in flow(1+j+2*v, fa))]
                series.extend(symbolic_b(j, u, v, tables))
                a, b, mapped = [compose(rows, powers, WEIGHT-j, ORDER-v) for rows in series]
                if not j:
                    fourth = ((2, 0),)*4
                    require(a.get(fourth, ZERO)[0] and b.get(fourth, ZERO)[0], 'F_2^4 witness')
                require(mapped == {k: scale(row, 2) for k, row in a.items()},
                        ("branch map", j, u, v))
                for key in keys:
                    w, r = degree(key)
                    if j+w > WEIGHT or v+r > ORDER:
                        continue
                    multiplicity = prod(factorial(d) for d in Counter(key).values())
                    for alpha, raw, got in ((1, fa, a), (Q(4, 3), fb, b)):
                        want = lagrange(alpha, j+w, len(key), v+r,
                                        linear(raw, alpha+j+2*v))
                        require(got.get(key, ZERO) == scale(want, Q(1, multiplicity)),
                                ("direct inversion", j, u, v, key, alpha))
                    counts[len(key), int(j > 0)] += ORDER+1-v-r
                    if key and j and any(a.get(key, ZERO)) and any(b.get(key, ZERO)):
                        seen.add(len(key))
    require(seen == {1, 2, 3}, "nonzero F^d G witnesses")
    require(len(keys) == 341 and sum(counts.values()) == 4619, "marker coverage")
    print("PASS: theta^i R reduction through i =", MAX_MOMENT,
          "including the inhomogeneous constant.")
    print("PASS: both direct inversions and H_b -> 2 H_a; weight <=", WEIGHT,
          "z degree <=", ORDER, "; scalar slots per branch:", sum(counts.values()))
    print("PASS: nonzero mixed F G, F^2 G and F^3 G terms and the F_2^4 term.")


if __name__ == "__main__":
    main()
