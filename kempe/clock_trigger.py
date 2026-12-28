"""All N+1-node triggers for the unequal-ratio clock (standard Python).

    python -B kempe/clock_trigger.py

Exact rational interpolation checks the real two-point kernel and the
diagonal law, without specifying lambda. Separate numerical tests solve
the trigger equations and compare the weighted matrices in both directions.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import acos, atan2, cos, fsum, pi, sin, sqrt

if __package__:
    from . import slot_clock
else:
    import slot_clock


def exact_row(ratios, x):
    """x=cos(psi); E=sin(Theta)/sin(psi) by continuation at the endpoints."""
    C, E, rate = Q(1), Q(0), Q(0)
    row = [C]
    for r in ratios:
        den = 1+2*r*x+r*r
        u, v = ((1+r*r)*x+2*r)/den, (1-r*r)/den
        old = C
        C, E = u*C-(1-x*x)*v*E, v*C+u*E
        row.append(C-r*old)
        rate += v
    assert C*C+(1-x*x)*E*E == 1
    B = x*C-(1-x*x)*E  # cos(S)
    return row, C, E, B, rate


def check_kernel(ratios):
    """A degree certificate for each rational ratio list, not angular sampling.

    With P=prod(1+2*r*x+r^2), P*C, P*B, P*E have degrees <= N, N+1, N-1;
    all P*row[j] have degree <= N. Thus the cross-multiplied off-diagonal
    discrepancy times P(x)P(y) has degree <= N+1 in each variable. On the
    diagonal, P(x)^2 times the discrepancy has degree <= 2N. The grid has
    2N+3 distinct abscissae. Diagonal pairs in the first identity are 0=0.
    """
    n = len(ratios)
    scale = [Q(1)]+[2/(1-r*r) for r in ratios]
    grid = {Q(i, n+1): exact_row(ratios, Q(i, n+1)) for i in range(-n-1, n+2)}

    def kernel(u, v):
        return sum(a*b*t for a, b, t in zip(u, v, scale))

    for x, (row, C, E, B, rate) in grid.items():
        for y, (other, D, _, F, _) in grid.items():
            assert (y-x)*kernel(row, other) == C*F-D*B
        diagonal = kernel(row, row)
        assert diagonal == rate+C*(C+x*E)
        assert C*C-2*x*C*B+B*B == 1-x*x
        if abs(x) == 1:
            assert B == x*C and diagonal == 2*rate+1
        elif C:
            # At ANY interior trigger B=lambda*C the diagonal contribution
            # C(C+xE) = C(C-xB)/(1-x^2) = (1-lambda*x)/|w-lambda|^2.
            lam = B/C
            assert diagonal == rate+(1-lam*x)/(1-2*lam*x+lam*lam)
    return len(grid)**2+len(grid)


def _theta(ratios, u, v):
    """Unwrapped Theta; u=cos(psi/2), v=sin(psi/2)."""
    return fsum(2*atan2((1-r)*v, (1+r)*u) for r in ratios)


def _solve(residual):
    """Bisection in distance to the nearer endpoint to preserve small gaps."""
    right = residual(1.0, 1.0) < 0  # equal half-angle coordinates at pi/2
    lo, hi = 0.0, pi/2
    for _ in range(120):
        angle = (lo+hi)/2
        if angle == lo or angle == hi:
            break
        c, s = cos(angle/2), sin(angle/2)
        u, v = (s, c) if right else (c, s)
        if (residual(u, v) < 0) != right:
            lo = angle
        else:
            hi = angle
    return u, v


def _triggers(ratios, lam):
    """Yield (cos(psi/2), sin(psi/2), weight) in the order of increasing psi."""
    if not -1 <= lam <= 1 or any(not 0 < r < 1 for r in ratios):
        raise ValueError("need -1 <= lambda <= 1 and 0 < r_j < 1")

    def residual(u, v):
        # arg(w-lam)-pi/2 = atan2(lam-cos(psi), sin(psi)).
        # Subtract half-turns symbolically. With r close to one, lambda=-1
        # gives a node where an O(sqrt(1-r)) phase must not be lost to pi.
        terms = [atan2((1+lam)*v*v-(1-lam)*u*u, 2*u*v)]
        turns = -k
        for r in ratios:
            a, b = (1+r)*u, (1-r)*v
            if a >= b:
                terms.append(2*atan2(b, a))
            else:
                turns += 1
                terms.append(-2*atan2(a, b))
        return fsum(terms+[turns*pi])

    n = len(ratios)
    for k in range(n+1):
        if lam == 1 and k == 0:
            u, v = 1.0, 0.0
        elif lam == -1 and k == n:
            u, v = 0.0, 1.0
        else:
            u, v = _solve(residual)
        rate = fsum((1-r)*(1+r)/(((1+r)*u)**2+((1-r)*v)**2) for r in ratios)
        # d arg(w-lambda)/d psi in a form stable as lambda tends to +/-1.
        extra = 0.5
        if abs(lam) < 1:
            norm = ((1-lam)*u)**2+((1+lam)*v)**2
            extra += (1-lam)*(1+lam)/(2*norm)
        yield u, v, (0.5 if u*v == 0 else 1.0)/(rate+extra)


def positions(ratios, lam=0.0):
    """Pairs (psi in radians, weight). The last angle can round to pi."""
    for u, v, weight in _triggers(tuple(ratios), lam):
        yield 2*atan2(v, u), weight


def _response(ratios, u, v):
    """Normalized real D_j, evaluated by complex rod products, not angles."""
    half = complex(u, v)
    Z = 1+0j
    row = [1.0]
    for r in ratios:
        den = complex((1+r)*u, -(1-r)*v)
        # D_j=(1-r^2)*Z_(j-1)*w/(1+r*w)
        row.append(sqrt(2*(1-r)*(1+r))*(Z*half/den).real)
        Z *= den.conjugate()/den
    return row, Z, half**2


def dot(a, b):
    return fsum(x*y for x, y in zip(a, b))


def check_family(ratios, lam):
    nodes = list(_triggers(ratios, lam))
    assert len(nodes) == len(ratios)+1
    assert all(u*V > v*U for (u, v, _), (U, V, _) in zip(nodes, nodes[1:]))
    assert (nodes[0][1] == 0) == (lam == 1)
    assert (nodes[-1][0] == 0) == (lam == -1)
    assert abs(fsum(w for _, _, w in nodes)-1) < 2e-12
    matrix = []
    for u, v, weight in nodes:
        row, Z, w = _response(ratios, u, v)
        assert abs(((w-lam)*Z).real) < 2e-11 and weight > 0
        matrix.append([sqrt(weight)*x for x in row])
    return max(abs(dot(a, b)-(i == j))
               for rows in (matrix, list(zip(*matrix)))
               for i, a in enumerate(rows) for j, b in enumerate(rows))


def check_equal(n, r):
    """For lambda=-r, arg(w+r)=(psi+theta)/2, so recover the old clock."""
    old = list(slot_clock.positions(n, r))
    new = list(_triggers([r]*n, -r))
    assert len(old) == len(new) == n+1
    for (theta, weight), (u, v, actual) in zip(old, new):
        assert abs(_theta((r,), u, v)-theta) < 2e-12
        assert abs(actual-weight) < 2e-12


def fixed_phase(ratios, beta):
    """Phase S=k*pi+beta of the terminal short rod; 0 <= beta < pi."""
    def phase(u, v):
        return _theta(ratios, u, v)+2*atan2(v, u)

    n = len(ratios)
    points = [_solve(lambda u, v: phase(u, v)-(k*pi+beta))
              for k in range(n+1) if k or beta]
    if beta == 0:
        points = [(1., 0.)]+points+[(0., 1.)]  # horizontal gives N+2 nodes
    rows = []
    for k, (u, v) in enumerate(points):
        row, Z, w = _response(ratios, u, v)
        assert abs(w*Z-(-1)**k*complex(cos(beta), sin(beta))) < 2e-12
        assert abs(Z.real-(-1)**k*cos(beta-2*atan2(v, u))) < 2e-12
        rows.append(row)
    return rows


def check_fixed(ratios):
    # If cos(beta) != 0, off-diagonal zeros demand a common cos(beta-psi).
    # This has at most two preimages in [0,pi], and only one for beta=0.
    # Positive weights cannot change which pairs have zero dot product.
    assert len(ratios) >= 2
    for beta in (0, pi/7, pi/3, pi/2, 2*pi/3, 4*pi/5):
        rows = fixed_phase(ratios, beta)
        products = [abs(dot(a, b)) for a, b in combinations(rows, 2)]
        if beta == pi/2:
            assert max(products) < 2e-10
        elif beta == 0:
            assert min(products) > 1e-5
        else:
            assert max(products) > 1e-5


def check_single_exception(r):
    # With just one cell, two preimages ARE possible. This fixed, nonvertical
    # phase has the same nodes as lambda=-2r/(1+r^2).
    c = sqrt((1+r*r)/2)
    beta = acos(-r/c)
    first, second = fixed_phase([r], beta)
    assert abs(dot(first, second)) < 1e-12
    for sign, (u, v, _), row in zip((1, -1), _triggers([r], -r/(c*c)), (first, second)):
        obs, Z, _ = _response([r], u, v)
        assert abs(Z.real-sign*c) < 1e-12
        assert abs(obs[1]-row[1]) < 1e-12


def main():
    if not __debug__:
        raise RuntimeError("Run without -O: assertions are the tests.")
    exact = [
        (Q(1, 2),),
        (Q(1, 4), Q(2, 3)),
        (Q(3, 5), Q(1, 9), Q(5, 6)),
        (Q(1, 3),)*5,
        (Q(1, 3), Q(19, 20), Q(2, 5), Q(3, 7), Q(1, 3)),
        tuple(Q(i, i+1) for i in range(1, 10)),
    ]
    print("Exact rational kernel checks:", sum(map(check_kernel, exact)))
    cases = [tuple(map(float, ratios)) for ratios in exact]
    cases += [(0.01, 0.999, 0.5, 0.76), (1-2**-48,)*4,
              (0.11, 1-2**-48, 0.5, 1-2**-52, 0.87),
              tuple(i/25 for i in range(1, 25))]
    parameters = (-1, -1+2**-24, -0.8, -0.25, 0, 0.25, 0.8, 1-2**-24, 1)
    worst = max(check_family(rs, lam) for rs in cases for lam in parameters)
    print(f"{len(cases)*len(parameters)} clock matrices; largest Gram error {worst:.3g}.")
    assert worst < 2e-11
    for r in (0.1, 0.5, 0.8, 0.95):
        check_single_exception(r)
        for n in (1, 2, 5, 12, 24):
            check_equal(n, r)
    for ratios in cases[1:6]:
        check_fixed(ratios)
    print("Old clock at lambda=-r, fixed-phase obstruction and N=1 exception passed.")


if __name__ == "__main__":
    main()
