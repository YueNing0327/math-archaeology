"""Two tori: exact root permutations and bounds, sampled floating-point paths.

    python -B kempe/curve-rank/tori.py
    python -B kempe/curve-rank/tori.py 4 5

The geometric samples are not a proof of no collisions. The separation and
coefficient bounds below are analytic; the permutation checks are exact.
"""
from argparse import ArgumentParser
from cmath import exp
from fractions import Fraction as F
from math import cos, factorial, fsum, pi, sin, sqrt


def sizes(r, s):
    if not (2 <= r < s and not r % 2 and s % 2):
        raise ValueError("Need positive even r and odd s > r.")
    b = (s-r+1)//2
    return s-b, b+1


def cycle(s, entries):
    p = list(range(s))
    for i, j in zip(entries, entries[1:]+entries[:1]):
        p[i] = j
    return tuple(p)


def compose(a, b):
    return tuple(a[i] for i in b)


def inverse(a):
    rev = [0]*len(a)
    for i, j in enumerate(a):
        rev[j] = i
    return tuple(rev)


def generators(m, n):
    s = m+n-1
    return cycle(s, list(range(m))), cycle(s, [0]+list(range(m, s)))


def generated_order(generators):
    """Finite BFS, using byte translations for the small groups tested here."""
    start = bytes(range(len(generators[0])))
    tables = [bytes.maketrans(start, bytes(g)) for g in generators]
    reached, stack = {start}, [start]
    while stack:
        x = stack.pop()
        for t in tables:
            y = x.translate(t)
            if y not in reached:
                reached.add(y)
                stack.append(y)
    return len(reached)


def check_permutations(r, s):
    m, n = sizes(r, s)
    a, b = generators(m, n)
    assert {k for k in range(s) if a[k] != k and b[k] != k} == {0}
    identity = tuple(range(s))
    commutators = []
    x = identity
    for _ in range(1, m):
        x = compose(a, x)
        y = identity
        for _ in range(1, n):
            y = compose(b, y)
            c = compose(compose(x, y), inverse(compose(y, x)))
            assert c == cycle(s, [0, x[0], y[0]])
            commutators.append(c)
    # Cross triples generate all (0,i,j): conjugate two with a common
    # endpoint to get a same-side triple, then allow both orientations.
    triples = set(commutators)
    triples.update(inverse(c) for c in commutators)
    for i in range(1, s):
        for j in range(1, s):
            if i == j:
                continue
            goal = cycle(s, [0, i, j])
            if goal not in triples:
                k = m if i < m else 1
                u, v = cycle(s, [0, i, k]), cycle(s, [0, j, k])
                assert u in triples and v in triples
                assert compose(compose(u, v), inverse(u)) == goal
    if s <= 9:
        assert generated_order((a, b)) == factorial(s)//(2 if m % 2 else 1)
        # Use just two cross stars, not all (m-1)(n-1) generators.
        stars = [c for c in commutators if c[0] == 1 or c[c[0]] == m]
        assert generated_order(stars) == factorial(s)//2
    return len(commutators)


def product_bounds(r, s):
    """Exact global lower bounds for products of all chords from one root.

    Real/complex distance >= y/(1+|z|^2)>1/5 since 5y-1-|z|^2 >= 3-sqrt(5).
    Opposite half-planes give >= 2/5 by AM-GM. For either rotating k-gon
    and the other l-gon minus its tangent point, within one half-plane:
      moving root -> k * product_{j=1..l-1} 2 sin^2(pi*j/l) = k*l^2/2^(l-1);
      fixed root -> (l/2) * (R^k-1) >= l*k*sin^2(pi/l) >= 4*k/l.
    R is its distance to the moving centre. Both are Euclidean products;
    conversion to projective chords costs at most a factor 12 per term.
    """
    m, n = sizes(r, s)
    same = min(min(F(k*l*l, 2**(l-1)), F(4*k, l)) for k, l in ((m, n), (n, m)))
    real = F(2*r, 2**(2*r-1)*5**(2*s))
    other = F(2**s, 5**(2*r+s)*12**(s-1))*same
    return real, other


def rational_radius(r, s):
    """A sufficient strict relative coefficient l1 error threshold.

    sin^2(pi/m)/6 >= 2/(3*m^2) by concavity of sine. At distance rho
    from one root each other chord retains >= (1-1/(2d)) of its length.
    Multiply the bounds and divide by 2^d (unit linear factors).
    """
    m, _ = sizes(r, s)
    d = r+s
    rho = F(1, 3*d*m*m)
    # min(product_bounds) >= 192/60^d: the same-half-plane factor
    # exceeds 16/2^s, and r >= 2.  Since (1-1/(2d))^(2d-1) > 1/3
    # and 192 * 2^d >= 9 d^3 for d >= 5, even 240^(-d) is sufficient.
    radius = rho * F(2*d-1, 2*d)**(2*d-1) * min(product_bounds(r, s)) / 2**d
    assert radius >= F(1, 240**d)
    return radius


def unit_point(z):
    scale = sqrt(1+abs(z)**2)
    return 1/scale, z/scale


def roots(r, s, mode, real_phase, complex_phase):
    """Homogeneous (X,Y) coordinates with Y/X=z; includes real infinity."""
    m, n = sizes(r, s)
    left = [-1+2j + exp(2j*pi*(i+(complex_phase if mode == 0 else 0))/m)
            for i in range(m)]
    right = [1+2j - exp(2j*pi*(i+(complex_phase if mode == 1 else 0))/n)
             for i in range(n)]
    # Label 0 belongs to whichever polygon is moving.
    nonreal = [left[0] if mode == 0 else right[0]]+left[1:]+right[1:]
    angles = (pi*(i+2*real_phase)/(2*r) for i in range(2*r))
    pairs = [unit_point(z) for z in nonreal+list(map(complex.conjugate, nonreal))]
    return [(cos(t), sin(t)) for t in angles]+pairs


def chord(u, v):
    return abs(u[0]*v[1] - u[1]*v[0])


def coefficients(points):
    """Multiply the unit linear factors, preserving their scale and sign."""
    poly = [1]
    for x, y in points:
        new = [0]*(len(poly)+1)
        for j, a in enumerate(poly):
            new[j] -= a*y
            new[j+1] += a*x
        poly = new
    return poly


def difference(a, b):
    return fsum(abs(x-y) for x, y in zip(a, b))/fsum(map(abs, a))


def sample(r, s, steps=16):
    m, n = sizes(r, s)
    d = r+s
    delta = min(sin(pi/(2*r)), 1/12, sin(pi/m)**2/6)
    stronger = sin(pi/m)**2/6
    rho = stronger/(2*d)
    lower = tuple(map(float, product_bounds(r, s)))
    threshold = rho*(1-1/(2*d))**(2*d-1)*min(lower)/2**d
    old = (delta/3)*(2*delta/3)**(2*d-1)/2**d
    assert 0 < old <= threshold and 0 < float(rational_radius(r, s)) <= threshold*(1+1e-12)
    init = roots(r, s, 0, 0, 0)
    closest, error, count = 1.0, 0.0, 0
    for mode, permutation in enumerate(generators(m, n)):
        end = roots(r, s, mode, 1, 1)
        for i in range(2*r):
            assert chord(end[i], init[(i+2) % (2*r)]) < 1e-12
        for j in range(2*r, 2*d):
            start = 2*r if j < 2*r+s else 2*r+s
            assert chord(end[j], init[start+permutation[j-start]]) < 1e-12
        for k in range(steps+1):
            t = k/steps
            for x0, y0, x1, y1 in ((0, t, 1, t), (t, 0, t, 1)):
                f = coefficients(roots(r, s, mode, x0, y0))
                g = coefficients(roots(r, s, mode, x1, y1))
                assert fsum(map(abs, f)) <= 2**d*(1+1e-12)
                error = max(error, difference(f, g))
            for l in range(steps+1):
                points = roots(r, s, mode, l/steps, t)
                products = [1.0]*(2*d)
                for i, a in enumerate(points):
                    for j in range(i):
                        distance = chord(a, points[j])
                        products[i] *= distance
                        products[j] *= distance
                        closest = min(closest, distance)
                assert min(products[:2*r]) >= lower[0]*(1-1e-11)
                assert min(products[2*r:]) >= lower[1]*(1-1e-11)
                count += 1
    assert closest >= stronger*(1-1e-11)
    assert error < 1e-8
    return count, closest, error, old, threshold


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("counts", nargs="*", type=int, metavar="COUNT", help="r s")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O.")
    if args.counts:
        if len(args.counts) != 2:
            parser.error("Pass exactly two counts: r s.")
        r, s = args.counts
        try:
            m, n = sizes(r, s)
        except ValueError as exc:
            parser.error(str(exc))
        print(f"m={m}, n={n}, image={'A' if m % 2 else 'S'}_{s}")
        radius = rational_radius(r, s)
        if radius.denominator.bit_length() < 2000:
            print("Strict relative l1 coefficient tolerance (rational):", radius)
        else:
            bits = radius.denominator.bit_length()-radius.numerator.bit_length()+1
            print(f"Sufficient strict relative l1 coefficient tolerance: 2^(-{bits}).")
        if s <= 11:
            count, gap, err, old, bound = sample(r, s)
            print(f"{count} samples: min chord {gap:.6g}, max relative closure error {err:.3g}.")
            print(f"Analytic thresholds evaluated in floats: basic {old:.6g}, product {bound:.6g}.")
        return
    tests = groups = triples = points = 0
    worst = 0
    for s in range(3, 32, 2):
        for r in range(2, s, 2):
            triples += check_permutations(r, s)
            rational_radius(r, s)
            tests += 1
            if s <= 9:
                groups += 1
                count, _, err, _, _ = sample(r, s)
                points += count
                worst = max(worst, err)
    print(f"Exact: {tests} root types, {triples} cross commutators through s=31.")
    print(f"Exact: {groups} generated groups and commutator groups enumerated through s=9.")
    print(f"Float: {points} torus samples, max relative closure error {worst:.3g}.")


if __name__ == "__main__":
    main()
