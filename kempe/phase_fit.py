"""Exact doubled-phase interpolation for finite mixtures of exponentials.

Run: python -B kempe/phase_fit.py   (standard library only).
Coefficients are in increasing powers of s; complex numbers are rational
(real, imaginary) pairs. A law is a tuple of (mean, probability) pairs.
fit() reconstructs G over Q. recover() also extracts *rational* means
by the rational-root test, meant for small examples, not large data.
recover_chain(n, m, records) starts from reflected_wait observations.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt, lcm, prod

if __package__:
    from . import reflected_wait
else:
    import reflected_wait


def multiply(a, b):
    c = [Q(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return tuple(c)


def factors(values):
    result = (Q(1),)
    for value in values:
        result = multiply(result, (1, value))
    return result


def evaluate(poly, s):
    value = Q(0)
    for c in reversed(poly):
        value = value*s+c
    return value


def numerator_denominator(law):
    means, weights = zip(*law)
    assert all(x > 0 for x in means+weights) and sum(weights) == 1
    p = [Q(0)]*len(means)
    for i, weight in enumerate(weights):
        for j, c in enumerate(factors(means[:i]+means[i+1:])):
            p[j] += weight*c
    return tuple(p), factors(means)


def from_law(law):
    p, q = numerator_denominator(law)
    return multiply(p, tuple((-1)**j*c for j, c in enumerate(q)))


def transform(law, omega):
    """Direct sum F(i omega), independent of polynomial interpolation."""
    a = b = Q(0)
    for mean, probability in law:
        x = mean*omega
        term = Q(probability)/(1+x*x)
        a += term
        b -= x*term
    return a, b


def phase(z):
    """conjugate(z)/z."""
    a, b = z
    n = a*a+b*b
    if n == 0:
        raise ValueError("Phase of zero is undefined")
    return (a*a-b*b)/n, -2*a*b/n


def polynomial_phase(g, omega):
    x = -omega*omega
    return phase((evaluate(g[::2], x), omega*evaluate(g[1::2], x)))


def samples(law, frequencies):
    return tuple((Q(w), phase(transform(law, Q(w)))) for w in frequencies)


def row(w, z, degree):
    # For Z=X+iY in the upper semicircle and G(iw)=x+iy:
    # G(-iw)=Z G(iw) iff Y*x+(1+X)*y=0.
    x, y = z
    return [(-w*w)**(j//2)*(y if j % 2 == 0 else w*(1+x))
            for j in range(1, degree+1)] + [-y]


def solve(data, degree):
    """Affine solution set for g_1,...,g_degree with g_0=1; None if empty."""
    rows = [row(w, z, degree) for w, z in data]
    pivots = []
    for col in range(degree):
        i = len(pivots)
        pivot = next((j for j in range(i, len(rows)) if rows[j][col]), None)
        if pivot is None:
            continue
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [x/rows[i][col] for x in rows[i]]
        for j, r in enumerate(rows):
            if j != i and r[col]:
                rows[j] = [x-r[col]*y for x, y in zip(r, rows[i])]
        pivots.append(col)
    if any(r[-1] for r in rows[len(pivots):]):
        return None
    particular = [Q(0)]*degree
    for i, col in enumerate(pivots):
        particular[col] = rows[i][-1]
    kernel = []
    for free in sorted(set(range(degree))-set(pivots)):
        vector = [Q(0)]*degree
        vector[free] = Q(1)
        for i, col in enumerate(pivots):
            vector[col] = -rows[i][free]
        kernel.append(tuple(vector))
    return tuple(particular), kernel


def fit(data, m):
    """Recover the minimal normalized G given a promise of at most m means."""
    data = tuple((Q(w), (Q(x), Q(y))) for w, (x, y) in data)
    if m < 1 or len(data) < 2*m-1 or len({w for w, _ in data}) != len(data):
        raise ValueError("Need at least 2m-1 distinct positive frequencies")
    if any(w <= 0 or y <= 0 or x*x+y*y != 1 for w, (x, y) in data):
        raise ValueError("Require positive frequencies and upper semicircle phases")
    for degree in range(1, 2*m, 2):
        result = solve(data, degree)
        if result is None:
            continue
        coefficients, kernel = result
        g = (Q(1),)+coefficients
        if kernel or not g[-1] or any(polynomial_phase(g, w) != z for w, z in data):
            raise ValueError("No unique minimal phase fit")
        return g
    raise ValueError("Inconsistent phase data")


def divisors(n):
    for i in range(1, isqrt(n)+1):
        if n % i == 0:
            yield i
            if i*i != n:
                yield n//i


def recover(g):
    """Extract Q(-s) using only the positive roots, then recover residues."""
    scale = lcm(*(c.denominator for c in g))
    roots = {Q(a, b) for a in divisors(scale) for b in divisors(abs(int(g[-1]*scale)))
             if evaluate(g, Q(a, b)) == 0}
    if 2*len(roots) != len(g):
        raise ValueError("Expected distinct rational positive roots")
    means = tuple(sorted(1/r for r in roots))
    p = g
    for mean in means:  # synthetic division by 1-mean*s
        quotient = [p[0]]
        for c in p[1:-1]:
            quotient.append(c+mean*quotient[-1])
        assert p[-1] == -mean*quotient[-1]
        p = tuple(quotient)
    law = tuple((t, evaluate(p, -1/t)/prod(1-u/t for u in means if u != t))
                for t in means)
    if any(weight <= 0 for _, weight in law) or sum(weight for _, weight in law) != 1:
        raise ValueError("Not a positive normalized mixture")
    assert from_law(law) == g
    return law


def _wait_laws(laws):
    """reflected_wait takes (probability, mean), unlike this module."""
    return tuple(tuple((p, t) for t, p in law) for law in laws)


def recover_chain(n, m, records):
    """From (omega, baseline, even contrasts) recover (mean, p) by site."""
    if n < 1:
        raise ValueError("Need at least one site")
    records = tuple((Q(w), y, contrasts) for w, y, contrasts in records)
    sites = [[] for _ in range(n)]
    for w, baseline, contrasts in records:
        phases, _ = reflected_wait.recover(n, w, baseline, contrasts)
        for site, z in zip(sites, phases):
            site.append((w, (z.real, z.imag)))
    laws = tuple(recover(fit(site, m)) for site in sites)
    waiting = _wait_laws(laws)
    for w, baseline, contrasts in records:
        if reflected_wait.observe(waiting, w) != (baseline, contrasts):
            raise ValueError(f"Reconstructed chain disagrees with readings at {w}")
    return laws


def check_recovery(law, m):
    data = samples(law, (Q(j, 3) for j in range(1, 2*m)))
    g = fit(data, m)
    assert g == from_law(law) and recover(g) == law
    # A redundant degree budget leaves exactly the even multiplier free.
    _, kernel = solve(data, 2*m-1)
    assert len(kernel) == m-len(law)
    print(f"bound={m}, recovered {len(law)} means: " +
          ", ".join(f"{mean} (p={weight})" for mean, weight in law))


def all_products(laws, w):
    """All signed Fourier products, including every prefix/suffix split."""
    out = []
    for signs in product((-1, 1), repeat=len(laws)):
        a, b = Q(1), Q(0)
        for law, sign in zip(laws, signs):
            x, y = transform(law, sign*w)
            a, b = a*x-b*y, a*y+b*x
        out.append((a, b))
    return tuple(out)


def check_chain(a, b):
    pure = ((Q(2, 5), Q(1)),)
    for laws in ((a, b), (b, a), (a, pure, b), (a, a, b, a)):
        records = [(w, *reflected_wait.observe(_wait_laws(laws), w)) for w in (1, 2, 3)]
        assert recover_chain(len(laws), 2, records) == laws
    # A common scale on one frequency leaves even the recovered phases
    # unchanged. It must nevertheless fail the forward check.
    w, baseline, contrasts = records[-1]
    scale = reflected_wait.Gaussian(Q(1, 2))
    bad = (w, baseline*scale, {j: z*scale for j, z in contrasts.items()})
    assert (reflected_wait.recover(len(laws), *bad)
            == reflected_wait.recover(len(laws), *records[-1]))
    try:
        recover_chain(len(laws), 2, [*records[:-1], bad])
    except ValueError:
        pass
    else:
        raise AssertionError("Phase-preserving amplitude error was not detected")
    print("Blind chains: AB, BA, A-pure-B, AABA recovered; rescaled data rejected.")


def check_swap():
    a = ((Q(1, 3), Q(1, 2)), (Q(5, 3), Q(1, 2)))
    b = ((Q(1, 4), Q(1, 3)), (Q(1), Q(2, 3)))
    ga, gb = from_law(a), from_law(b)
    assert ga == (1, -1, -Q(13, 9), Q(5, 9))
    assert gb == (1, -Q(3, 4), -Q(3, 8), Q(1, 8))
    # t=w^2, Z=(1+iwR)/(1-iwR). Difference numerator of R_A and R_B.
    left, right = multiply((9, 5), (8, 3)), multiply((6, 1), (9, 13))
    assert tuple(x-y for x, y in zip(left, right)) == (18, -20, 2)
    pa, qa = numerator_denominator(a)
    pb, qb = numerator_denominator(b)
    assert (multiply(pa, pb), multiply(qa, qb)) == (multiply(pb, pa), multiply(qb, qa))
    for w, r in [(1, Q(7, 11)), (3, Q(3, 7))]:
        assert phase(transform(a, w)) == phase(transform(b, w)) == phase((1, -w*r))
        assert all_products((a, b), w) == all_products((b, a), w)
    assert all_products((a, b), 2) != all_products((b, a), 2)
    for law in (a, b):
        data = samples(law, (1, 3, 2))
        assert len(solve(data[:2], 3)[1]) == 1
        assert recover(fit(data, 2)) == law
    print("AB and BA: same total law and signed products at 1,3; distinguished at 2.")
    check_chain(a, b)
    check_recovery(a, 4)


def check_perturbation(m):
    """Preserve interlacing by signs at rational endpoints, no root rounding."""
    # Ordered by decreasing absolute root: +1, -1/2, +1/3, ..., +1/(2m-1).
    n = 2*m-1
    g = factors((-1)**j*j for j in range(1, n+1))
    law = recover(g)
    data = samples(law, range(1, n+1))
    assert fit(data, m) == g
    _, kernel = solve(data[:-1], n)
    assert len(kernel) == 1
    direction = (Q(0),)+kernel[0]
    cuts = [Q(2)] + [(Q(1, j)+Q(1, j+1))/2 for j in range(1, n)] + [Q(0)]
    intervals = [(sign*cuts[j+1], sign*cuts[j]) for j in range(n)
                 for sign in [(-1)**j]]
    endpoints = {s for pair in intervals for s in pair}
    step = min(abs(evaluate(g, s)/(2*evaluate(direction, s))) for s in endpoints
               if evaluate(direction, s))
    other = tuple(x+step*y for x, y in zip(g, direction))
    assert other != g and other[0] == 1 and other[-1]
    for p in (g, other):
        assert all(evaluate(p, a)*evaluate(p, b) < 0 for a, b in intervals)
    # n disjoint sign changes exhaust degree n, giving simple alternating
    # signed roots by magnitude. Hence residues stay strictly positive.
    assert all(polynomial_phase(other, w) == z for w, z in data[:-1])
    assert polynomial_phase(other, n) != data[-1][1]
    print(f"m={m}: {n-1} matched phases, {n} interlacing root intervals; "
          f"frequency {n} separates.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to keep exact checks.")
    check_swap()
    check_recovery(((Q(2, 5), Q(1)),), 1)
    # P=1+4s+(11/3)s^2 has irrational roots. Their extraction is unnecessary.
    check_recovery(tuple((Q(j), Q(1, 3)) for j in (1, 2, 3)), 3)
    for size in range(1, 6):
        check_perturbation(size)
