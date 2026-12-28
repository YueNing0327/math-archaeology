"""Exact finite checks for the relative-force and logarithmic edge tests.

Run with python -B verify_ring_edge.py, also valid under -O. Standard library
only. These checks do not prove compactness or passage to an infinite edge.
"""
from fractions import Fraction as Q
from itertools import combinations, pairwise
from math import lcm, prod


def require(condition, *context):
    if not condition:
        raise AssertionError(context)


def configurations():
    # In mathematical indexing x_1=0, x_2=1. Include close neighbours,
    # strongly uneven spacings, the two-particle case and a remote tail.
    tail = (Q(102, 101), Q(9, 8), Q(3, 2), Q(2), Q(3), Q(6), Q(200))
    for size in range(len(tail)+1):
        for row in combinations(tail, size):
            yield (Q(0), Q(1))+row
    # Both particles beside a wide middle gap can lower their energy.
    yield (Q(0), Q(1), Q(5), Q(6))


def forces(x):
    return tuple(sum(1/(a-b) for b in x if b != a) for a in x)


def distance_product(x):
    return prod(b-a for a, b in combinations(x, 2))


def gap_product(x):
    return prod(b-a for a, b in pairwise(x))


def neighbouring_gaps(x, i):
    if i > 0:
        yield x[i]-x[i-1]
    if i+2 < len(x):
        yield x[i+2]-x[i+1]


def inward_moves(x, i, h, products, f, initial):
    """Move *one* endpoint at a time; all exponentials used here are rational."""
    a, b = x[i:i+2]
    d = b-a
    require(0 < h < d, "illegal inward step", x, i, h)
    # Factors in exp(h A^L_{i+1}) and exp(h A^R_i), respectively.
    left = [(b-t)/(b-h-t) for t in x if t != b]
    right = [(a+h-t)/(a-t) for t in x if t != a]
    require(min(left+right) > 0, "crossing", x, i, h)
    left_row = x[:i+1]+(b-h,)+x[i+2:]
    right_row = x[:i]+(a+h,)+x[i+1:]
    after_left = distance_product(left_row)
    after_right = distance_product(right_row)
    # For energy -log(product of distances), the energy changes are
    # h A^L and -h A^R. Check both orientations against the full energy.
    require(prod(left)*after_left == initial and prod(right)*initial == after_right,
            "energy signs", x, i, h)
    corrections = [1+h*(d-h)/p for p in products]
    ratio = prod(left)/prod(right)
    require(ratio == (d/(d-h))**2/prod(corrections), "step formula", x, i, h)
    require(all(r > 1 for r in corrections), "positive log losses", x, i, h)
    # For r>0, 1-1/r <= log(r) <= r-1. Both endpoint tangent bounds
    # are exact rational expressions. In particular A^L-A^R >= F_{i+1}-F_i.
    require(sum(1-1/r for r in left) == h*f[i+1] and
            sum(r-1 for r in right) == h*f[i], "force tangents", x, i, h)
    # Using the same bounds on the grouped formula gives a second bracket.
    lower = 2/d-(d-h)*sum(1/p for p in products)
    upper = 2/(d-h)-(d-h)*sum(1/(p+h*(d-h)) for p in products)
    require(f[i+1]-f[i] <= lower < upper, "gap bounds", x, i, h)
    require((lower <= 0 or ratio > 1) and (upper >= 0 or ratio < 1),
            "log sign", x, i, h)
    if after_left <= initial and after_right <= initial:
        require(ratio >= 1 and upper >= 0, "stable inward moves", x, i, h)
    # Additional nearest-neighbour repulsion. Check against the two full
    # products in raw coordinates, with a legal move on either side.
    nearest = gap_product(x)
    left_gap, right_gap = gap_product(left_row), gap_product(right_row)
    neighbours = tuple(neighbouring_gaps(x, i))
    for eta in (1, 2):
        original = initial*nearest**eta
        moved_left = after_left*left_gap**eta
        moved_right = after_right*right_gap**eta
        expected = ratio*(d/(d-h))**(2*eta)/prod(1+h/g for g in neighbours)**eta
        require(original**2 == expected*moved_left*moved_right,
                "weighted inward formula", x, i, h, eta)
        if moved_left <= original and moved_right <= original:
            require(expected >= 1, "weighted stability sign", x, i, h, eta)
    return (after_left <= initial, after_right <= initial)


def check_gaps(x, f, outcomes):
    initial = distance_product(x)
    mesh = Q(1, lcm(*(v.denominator for v in x)))
    steps = 0
    for i, (a, b) in enumerate(zip(x, x[1:])):
        d = b-a
        products = [(a-t)*(b-t) for t in x if t != a and t != b]
        require(all(p > 0 for p in products), "adjacency", x, i)
        loss = 2-d*(f[i+1]-f[i])
        require(loss == d*d*sum(1/p for p in products), "force identity", x, i)
        # Each neighbouring gap separately constrains the ratio d/g.
        for j in (i-1, i+1):
            if 0 <= j < len(x)-1:
                g = x[j+1]-x[j]
                require(d*d/(g*(d+g)) <= loss, "gap comparison", x, i, j)
        for h in (mesh/2, d/101, d/2, 100*d/101):
            outcomes.add(inward_moves(x, i, h, products, f, initial))
            steps += 1
    return steps


def check_field(x, f):
    """Check the rational equation for every z off the poles, for this row."""
    s2, s3 = (sum(t**(-p) for t in x[1:]) for p in (2, 3))
    errors = [value-f[0] for value in f]
    weighted = sum(abs(e)/t**3 for e, t in zip(errors[1:], x[1:]))
    require(1 <= s3 <= s2 <= 3+weighted, "coefficient bounds", x)
    # Clearing prod(z-x_j)^2 yields a polynomial of degree at most 2n+1.
    # Thus 2n+2 distinct evaluations certify the identity on this row.
    probes = [-Q(j, 3) for j in range(1, len(x)+2)]
    probes.extend((a+b)/2 for a, b in zip(x, x[1:]))
    probes.extend((x[-1]+1, x[-1]+2))
    require(len(set(probes)-set(x)) == 2*len(x)+2, "probe count", x)
    for z in probes:
        field = sum(1/(z-t) for t in x)-f[0]
        derivative = -sum(1/(z-t)**2 for t in x)
        residual = sum(e/(t*t*(z-t)) for e, t in zip(errors[1:], x[1:]))
        require(derivative+field**2 == -3*s2-4*s3*z+2*z*z*residual,
                "regularized logarithmic derivative", x, z)
    return len(probes)


def check_family(x, eta):
    """Exact finite forms of ring-edge-family (3), (5) and (13)."""
    n = len(x)
    total = [sum((1+eta*(abs(i-j) == 1))/(a-b)
                 for j, b in enumerate(x) if i != j)
             for i, a in enumerate(x)]
    for i, (a, b) in enumerate(pairwise(x)):
        d = b-a
        near = sum(1/g for g in neighbouring_gaps(x, i))
        far = sum(1/((a-t)*(b-t)) for t in x if t != a and t != b)
        require(d*(total[i+1]-total[i]) == 2*(1+eta)-eta*d*near-d*d*far,
                "weighted force difference", x, i, eta)

    # The slope is n in raw coordinates. The positions need not satisfy
    # stationarity: keep *all* the residual poles on the right-hand side.
    # Clearing prod(z-x_j)^2 gives degree <= 2n+2, so use 2n+3 probes.
    probes = [x[0]-Q(i, 5) for i in range(1, n+3)]
    probes.extend((a+b)/2 for a, b in pairwise(x))
    probes.extend((x[-1]+1, x[-1]+2))
    require(len(set(probes)-set(x)) == 2*n+3, "family probe count", x)
    for z in probes:
        inverse = [1/(z-t) for t in x]
        field = sum(inverse)-n*z
        squares = sum(v*v for v in inverse)
        derivative = -squares-n
        w = sum(u*v for u, v in pairwise(inverse))
        require(abs(w) <= squares, "nearest field bound", x, z)
        residual = sum((value-n*t)/(z-t) for value, t in zip(total, x))
        require(derivative+field**2+2*eta*w == n*n*z*z-2*n*n-n+2*residual,
                "raw family equation", x, z, eta)
    return len(probes)


def main():
    rows = gaps = steps = probes = 0
    family_rows = family_gaps = family_probes = 0
    outcomes = set()
    for x in configurations():
        f = forces(x)
        gaps += len(x)-1
        steps += check_gaps(x, f, outcomes)
        probes += check_field(x, f)
        raw = tuple(Q(5, 7)*v-Q(3, 2) for v in x)
        for eta in (Q(0), Q(1, 3), Q(1), Q(2)):
            family_probes += check_family(raw, eta)
            family_rows += 1
            family_gaps += len(raw)-1
        rows += 1
    require(len(outcomes) == 4, "both stability signs covered at both endpoints")
    print(f"PASS: {rows} normalized arrays, {gaps} adjacent force identities.")
    print(f"PASS: {steps} inward step identities, energy signs and bounds.")
    print(f"PASS: {probes} rational probes certify {rows} field identities.")
    print(f"PASS: {2*steps} additional weighted inward tests, eta=1,2.")
    print(f"PASS: {family_gaps} weighted force differences; {family_probes} "
          f"probes certify {family_rows} raw family identities.")


if __name__ == "__main__":
    main()
