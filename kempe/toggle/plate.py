"""Exact checks for two congruent plates; run: python -B kempe/toggle/plate.py

The spread is taken on SQUARED link lengths, including the centre. Only
standard-library rationals are used; square roots are never rounded.
"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def norm2(x):
    return dot(x, x)


def apply(A, x):
    return tuple(dot(row, x) for row in A)


def add(x, y, scale=1):
    return tuple(a+scale*b for a, b in zip(x, y))


def columns(A):
    return tuple(zip(*A))


def determinant(A):
    """Rational Gaussian elimination; the all-ones direction contributes +1."""
    rows = [list(row) for row in A]
    value = F(1)
    for i in range(len(A)):
        j = next(j for j in range(i, len(A)) if rows[j][i])
        if i != j:
            rows[i], rows[j] = rows[j], rows[i]
            value = -value
        pivot = rows[i][i]
        value *= pivot
        for row in rows[i+1:]:
            if row[i]:
                c = F(row[i], pivot)
                row[i:] = [x-c*y for x, y in zip(row[i:], rows[i][i:])]
    return value


def spread(values):
    return max(values)-min(values)


def projector(parts):
    """Onto block constants perpendicular to the all-ones vector."""
    n = sum(parts)
    labels = [i for i, size in enumerate(parts) for _ in range(size)]
    P = tuple(tuple(F(int(i == j), parts[i])-F(1, n) for j in labels)
              for i in labels)
    assert sum(P[i][i] for i in range(n)) == len(parts)-1
    assert all(not sum(row) and apply(P, row) == row for row in P)
    return P


def turn(P, u, v, r):
    """Return Q-I and alpha^2 for a Cayley rotation on span(u,v)=im(P)."""
    r = F(r)
    area2 = norm2(u)*norm2(v)-dot(u, v)**2
    assert area2 > 0 and apply(P, u) == u and apply(P, v) == v
    denom = 1+r*r*area2
    alpha2 = 4*r*r*area2/denom
    A = tuple(tuple(2*r*(u[i]*v[j]-v[i]*u[j])/denom-alpha2*entry/2
                    for j, entry in enumerate(row)) for i, row in enumerate(P))
    return A, alpha2


def isometry(A, spectra):
    """Check (Q-I)^T(Q-I) as a sum of scalar orthogonal projections."""
    n = len(A)
    assert not any(sum(row) for row in A)
    Q = [tuple(x+int(i == j) for j, x in enumerate(row)) for i, row in enumerate(A)]
    det = determinant(Q)
    assert det in (1, -1)
    expected = [[sum(a*P[i][j] for a, P in spectra) for j in range(n)] for i in range(n)]
    for (_, P), (_, R) in combinations(spectra, 2):
        assert all(not any(apply(P, row)) for row in R)
    for i, x in enumerate(columns(A)):
        for j, y in enumerate(columns(A)):
            assert dot(x, y) == expected[i][j] == -A[i][j]-A[j][i]
    return det


def check_simplex(A, spectra, t, det):
    """On 1-perp, p_i=e_i-1/n has radius^2=d/n; A p_i is column i."""
    n = len(A)
    d = n-1
    assert sum(t) == 0
    alpha2 = max(a for a, P in spectra)
    assert 0 < alpha2 <= 4
    radius2 = F(d, n)
    centre = norm2(t)
    links = [norm2(add(t, v)) for v in columns(A)]
    delta = spread([centre]+links)
    trace = sum(map(norm2, A))
    lift = sum(links)/n-centre
    assert lift == radius2*trace/d
    assert delta >= lift >= (2 if det == 1 else 1)*radius2*alpha2/d
    return delta, lift, links


def grouped(parts):
    n = sum(parts)
    k = len(parts)-1
    P = projector(parts)
    # c is the circumcentre of the k+1 projected vertices.
    c = tuple((P[i][i]-F(k, n))/2 for i in range(n))
    assert apply(P, c) == c and len(set(P)) == k+1
    assert all(norm2(add(v, c, -1)) == norm2(c)+F(k, n) for v in P)
    # Any vector of zero sum supported in a single block is a fixed axis.
    axis = [0]*n
    if parts[-1] > 1:
        axis[-2:] = [1, -1]
    assert not any(apply(P, axis))
    motions = [(tuple(tuple(-2*x for x in row) for row in P), F(4))]
    if k == 2:
        motions.append(turn(P, P[0], P[parts[0]], F(-2, 3)))
    for A, alpha2 in motions:
        spectrum = [(alpha2, P)]
        det = isometry(A, spectrum)
        assert det == (-1)**k
        t = add(axis, apply(A, c), -1)
        delta, lift, links = check_simplex(A, spectrum, t, det)
        assert len(set(links)) == 1 and delta == lift == k*alpha2/n
        # An off-centre perturbation must break equality.
        more, _, links = check_simplex(A, spectrum, add(t, P[0]), det)
        assert more > delta and len(set(links)) > 1
    return len(motions)


def mixed_spectrum():
    # In dimension four pick two orthogonal rotation planes with different
    # singular values. The trace step, not just the averaging step, is strict.
    n = 5
    P = projector((1, 2, 2))
    whole = projector((1,)*n)
    R = tuple(add(x, y, -1) for x, y in zip(whole, P))
    assert all(apply(R, row) == row for row in R)
    A, a = turn(P, P[0], P[1], 1)
    B, b = turn(R, R[1], R[3], F(1, 5))
    assert a != b
    combined = tuple(add(x, y) for x, y in zip(A, B))
    spectrum = [(a, P), (b, R)]
    det = isometry(combined, spectrum)
    assert det == 1
    _, lift, _ = check_simplex(combined, spectrum, (1, -2, -3, 4, 0), det)
    assert lift > F(2, n)*max(a, b)


def plane_norm2(x):
    """Rational coordinates (x,y) stand for Euclidean (x,y/sqrt(3))."""
    return x[0]**2+F(x[1]**2, 3)


TRIANGLE = ((0, 1), (F(1, 2), F(-1, 2)), (F(-1, 2), F(-1, 2)))


def plane_turn(r):
    # tan(theta/4)=sqrt(3)*r, u=R*alpha=4r/(1+3r^2).
    r = F(r)
    u = 4*r/(1+3*r*r)
    c = 1-3*u*u/2
    v = 3*u*(1-3*r*r)/(1+3*r*r)
    assert c*c+v*v/3 == 1
    A = ((c-1, -v/3), (v, c-1))
    assert 2*(1-c) == 3*u*u
    return tuple(apply(A, p) for p in TRIANGLE), u


def plane_lengths(images, u, t):
    centre = plane_norm2(t)
    links = [plane_norm2(add(t, v)) for v in images]
    assert sum(links)/3-centre == u*u
    # The spread of the three projections is sharp when two are equal.
    x, y, z = sorted((value-centre-u*u)/2 for value in links)
    assert x+y+z == 0
    sum2 = x*x+y*y+z*z
    assert sum2 == F(3, 2)*centre*u*u
    assert (z-x)**2-F(3, 2)*sum2 == (y-x)*(z-y)
    delta = spread([centre]+links)
    assert delta >= u*u
    assert delta**2 >= 9*centre*u*u
    return links+[centre]


def check_triangle():
    assert all(plane_norm2(v) == F(1, 3) for v in TRIANGLE)
    assert all(plane_norm2(add(x, y, -1)) == 1 for x, y in combinations(TRIANGLE, 2))
    count = 0
    for r in (0, F(1, 7), F(1, 3), F(1, 2), F(2, 3), 1, 2):
        images, u = plane_turn(r)
        for i in range(-4, 5):
            for j in range(-4, 5):
                values = plane_lengths(images, u, (F(i, 3), F(j, 3)))
                assert (not spread(values)) == (r == 0)
                count += 1
        assert spread(plane_lengths(images, u, (0, 0))) == u*u
    # The intended pure translation gives all four links length 2.
    assert plane_lengths(*plane_turn(0), (2, 0)) == [4]*4
    # A glide reflection makes all three outer lengths 2, but not the centre.
    # Q(x,y)=(x,-y), t=(sqrt(13)/2, 1/2) in these rational coordinates.
    links = [F(13, 4)+(F(1, 2)-2*y)**2/3 for x, y in TRIANGLE]
    centre = F(13, 4)+F(1, 12)
    assert links == [4]*3 and centre == F(10, 3)
    assert spread(links+[centre]) == F(4, 3)/2
    print(f"Plane: {count} translations/turns, plus the sharp glide reflection.")


def space_lengths(r):
    # Unit-edge tetrahedron: projected vertices (+-1/2,0),(0,+-1/2) and
    # physical heights +1/sqrt(8), -1/sqrt(8), respectively. Translation
    # is length 2 along the height axis and the axial coordinate cancels.
    tetra = [(F(x, 2), F(y, 2), z) for x, y, z in
             [(1, 0, 1), (-1, 0, 1), (0, 1, -1), (0, -1, -1)]]
    def length2(p):
        return norm2(p[:2])+F(p[2]**2, 8)
    assert all(length2(p) == F(3, 8) for p in tetra)
    assert all(length2(add(p, q, -1)) == 1 for p, q in combinations(tetra, 2))
    c, s = (1-r*r)/(1+r*r), 2*r/(1+r*r)
    assert c*c+s*s == 1
    alpha2 = 2*(1-c)
    A = ((c-1, -s), (s, c-1))
    links = [4+norm2(apply(A, p[:2])) for p in tetra]+[4]
    assert spread(links) == alpha2/4 == 2*F(3, 8)*alpha2/3
    return links, alpha2


def compare_orders():
    print("Unit edge, centre length 2. All deltas concern squared lengths.")
    print("r            plane delta          space delta          plane delta/u  space delta/alpha^2")
    for denom in (1, 3, 10, 100, 1000, 10**6):
        r = F(1, denom)
        images, u = plane_turn(r)
        t = tuple(2*x/u for x in images[0])
        plane = plane_lengths(images, u, t)
        assert plane == [(2+u)**2, 4-2*u+u*u, 4-2*u+u*u, 4]
        space, alpha2 = space_lengths(r)
        assert spread(plane) == 6*u and spread(space) == alpha2/4
        assert 1 <= spread(plane)/r <= 24
        assert F(1, 2) <= spread(space)/r**2 <= 1
        print(f"{str(r):12} {str(spread(plane)):20} {str(spread(space)):20} "
              f"{spread(plane)/u}              {spread(space)/alpha2}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    groups = turns = 0
    for d in range(2, 10):
        for count in (2, 3):
            for parts in combinations_with_replacement(range(1, d+1), count):
                if sum(parts) == d+1:
                    turns += grouped(parts)
                    groups += 1
    print(f"Simplex d=2..9: {groups} partitions, {turns} sharp motions, "
          f"{turns} off-centre perturbations.")
    mixed_spectrum()
    check_triangle()
    compare_orders()
