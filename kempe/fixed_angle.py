"""Exact and numerical checks of fixed-angle.md (Python 3 standard library).

Run from the repository root: python -B kempe/fixed_angle.py
All classifications, truncated moments and correction identities use Fraction.
Floating point is used separately for the phase cutoff and the two quadratures.
"""
from cmath import exp
from fractions import Fraction as Q
from math import acos, atan, cos, sin, pi, prod


def chain(first, lam, count):
    """Continue the forced moment ratios, stopping before a forbidden slot."""
    ratios = [first]
    while len(ratios) < count:
        value = lam - 1 / ratios[-1]
        if not 0 < value < 1:
            break
        ratios.append(value)
    return ratios


def admissible(ratios):
    assert all(0 < r < 1 for r in ratios)
    constants = [b + 1/a for a, b in zip(ratios, ratios[1:])]
    return not constants or (len(set(constants)) == 1 and constants[0] > 2*ratios[0])


def predicted_extension(first, lam, count):
    if lam == 2:
        return count*(1-first) < 1
    if lam < 2:
        angle = acos(float(lam/2))
        offset = atan(float(lam/2 - first)/sin(angle))
        distance = pi/2 - count*angle - offset
        assert abs(distance) > 1e-6  # Neither trigonometric fixture tests equality.
        return distance > 0
    # Both hyperbolic examples and the constant chain use the same root.
    rho = Q(1, 2)
    assert lam == rho + 1/rho
    b = (first - rho)/(1/rho - rho)
    a = 1-b
    return -b/a < rho**(2*count) if b <= 0 else b/a < rho**(2*count-1)


def clock(ratios):
    """Return the coefficients of Q and all moments through degree 2N+1."""
    assert len(ratios) >= 2 and admissible(ratios)
    degree = 2*len(ratios) - 1
    lam = ratios[1] + 1 / ratios[0]
    moments = [Q(1), ratios[0]]
    while len(moments) <= degree:
        moments.append(lam*moments[-1] - moments[-2])
    assert all(moments[i] == prod(ratios[:i]) for i in range(len(ratios)+1))

    u, v = ratios[-2:]
    g = (u-v)/(1-u*v)
    h = v + g
    kappa = h*(lam-2*ratios[0])
    assert h == u*(1-v*v)/(1-u*v) and kappa > 0
    for k in range(degree+1):
        value = moments[k] - h*moments[abs(k-1)] + g*moments[degree-k]
        assert value == (kappa if k == 0 else 0)
    for k in (degree+1, degree+2):
        moments.append(h*moments[k-1] - g*moments[k-degree])
    return h, g, kappa, moments


def responses(ratios):
    # Sparse Chebyshev coefficients for 1, B_1, ..., B_N.
    return [{0: Q(1)}] + [{j: Q(1), j-1: -r} for j, r in enumerate(ratios, 1)]


def inner(left, right, moments):
    return sum(a*b*(moments[i+j] + moments[abs(i-j)])/2
               for i, a in left.items() for j, b in right.items())


def check_exact(ratios):
    h, g, kappa, moments = clock(ratios)
    basis = responses(ratios)
    lam = ratios[1] + 1 / ratios[0]
    norms = [Q(1)] + [r*(lam-2*ratios[0])/2 for r in ratios[:-1]] + [kappa/2]
    for i, left in enumerate(basis):
        for j, right in enumerate(basis):
            assert inner(left, right, moments) == (norms[i] if i == j else 0)
    if len(set(ratios)) == 1:
        r = ratios[0]
        assert (h, g, kappa) == (r, 0, 1-r*r)
        assert all(value == r**k for k, value in enumerate(moments))
    return norms


def check_recovery(ratios, nominal):
    """The true ratios need not admit any common orthogonalizing measure."""
    count = len(ratios)
    true = [Q((-1)**j * (j+3), j+1) for j in range(count+1)]
    polynomial = {i: Q(0) for i in range(count+1)}
    for value, basis in zip(true, responses(ratios)):
        for i, coefficient in basis.items():
            polynomial[i] += value*coefficient
    weights = [nominal**j for j in range(2*count+1)]
    reported = [inner(polynomial, p, weights)/inner(p, p, weights)
                for p in responses([nominal]*count)]
    for j in range(count+1):
        correction = sum((nominal-ratios[i-1])*nominal**(i-j-1)*true[i]
                         for i in range(j+1, count+1))
        assert reported[j] == true[j] + correction
    delta = max(abs(r-nominal) for r in ratios)
    assert sum((x-y)**2 for x, y in zip(reported, true)) <= (
        (delta/(1-nominal))**2 * sum(x*x for x in true[1:]))
    restored = reported.copy()
    for j in reversed(range(count)):
        restored[j] = reported[j] - nominal*reported[j+1] + ratios[j]*restored[j+1]
    assert restored == true


def check_impossible():
    assert not admissible([Q(9, 10), Q(1, 10)])
    # This pair forces zero variance in B_1 (one support point only).
    assert not admissible([Q(4, 5), Q(7, 20)])
    bad = [Q(1, 2), Q(1, 2), Q(3, 4)]
    assert not admissible(bad)
    b0, b1, b2, b3 = responses(bad)
    # Test all four coefficient functionals, not a selection of angles.
    for k in range(4):
        moment = [Q(i == k) for i in range(4)]
        residual = (2*inner(b1, b2, moment) + Q(3, 4)*inner(b0, b2, moment)
                    - inner(b0, b3, moment) - Q(9, 8)*inner(b0, b1, moment))
        assert residual == (Q(1, 16) if k == 0 else 0)
    check_recovery(bad, Q(1, 2))


def node_angles(half_turns, degree, h, g, endpoints):
    """Use the real or imaginary part of z^(-half_turns) S(z) to bracket roots."""
    wave = sin if endpoints else cos

    def value(theta):
        return (wave(half_turns*theta) - h*wave((half_turns-1)*theta)
                + g*wave((half_turns-degree)*theta))

    angles = []
    steps = 4096
    start = 1 if endpoints else 0
    last = steps - 1 if endpoints else steps
    for k in range(start, last):
        lo, hi = k*pi/steps, (k+1)*pi/steps
        left, right = value(lo), value(hi)
        if not left:
            angles.append(lo)
        elif left*right < 0:
            for _ in range(60):
                mid = (lo+hi)/2
                if value(mid)*left <= 0:
                    hi = mid
                else:
                    lo = mid
            angles.append((lo+hi)/2)
    assert len(angles) == (half_turns-1 if endpoints else half_turns)
    return [0.0, *angles, pi] if endpoints else angles


def check_quadrature(ratios, norms, endpoints):
    h, g, kappa, moments = clock(ratios)
    h, g, kappa = map(float, (h, g, kappa))
    count = len(ratios)
    degree = 2*count - 1
    ell = degree if endpoints else degree + 2
    nodes = node_angles((ell+1)//2, degree, h, g, endpoints)
    assert len(nodes) == count + 1
    weights = []
    for theta in nodes:
        z = exp(1j*theta)
        value = 1 - h*z + g*z**degree
        phase = z**(ell+1)*value.conjugate()/value
        assert abs(phase - (1 if endpoints else -1)) < 1e-10
        speed = ell+1 - 2*((-h*z + degree*g*z**degree)/value).real
        assert speed > 0
        multiplicity = 1 if theta in (0.0, pi) else 2
        weights.append(multiplicity*kappa/(abs(value)**2 * speed))
    assert all(w > 0 for w in weights)
    errors = [abs(sum(w*cos(k*theta) for w, theta in zip(weights, nodes))
                  - float(moments[k])) for k in range(ell+1)]
    target = list(map(float, norms))
    if endpoints:
        target[-1] = kappa
    rows = [[1.0] + [cos(j*t)-float(r)*cos((j-1)*t)
                     for j, r in enumerate(ratios, 1)] for t in nodes]
    for i in range(count+1):
        for j in range(count+1):
            gram = sum(w*row[i]*row[j] for w, row in zip(weights, rows))
            errors.append(abs(gram - (target[i] if i == j else 0)))
    assert max(errors) < 1e-10, (ratios, endpoints, max(errors))
    return max(errors)


def main():
    check_impossible()
    # Tuple of (first ratio, lambda, permitted length, first failure on continuation).
    examples = [(Q(4, 5), Q(2), 4, True),
                (Q(8, 9), Q(2), 8, True),
                (Q(19, 20), Q(39, 20), 6, True),
                (Q(3, 4), Q(19, 12), 2, True),
                (Q(130, 257), Q(5, 2), 4, True),
                (Q(254, 511), Q(5, 2), 4, True),
                (Q(1, 2), Q(5, 2), 5, False)]
    for first, lam, count, stops in examples:
        ratios = chain(first, lam, count)
        assert len(ratios) == count and admissible(ratios)
        assert (len(chain(first, lam, count+1)) == count) == stops
        assert predicted_extension(first, lam, count)
        assert predicted_extension(first, lam, count+1) == (not stops)
        for j in range(count-1):
            assert abs(ratios[j+1]-ratios[j]) <= max(ratios)**(2*(count-2-j)+1)
        norms = check_exact(ratios)
        check_recovery(ratios, Q(1, 2))
        errors = [check_quadrature(ratios, norms, ends) for ends in (False, True)]
        print(f"first={first}, lambda={lam}, N={count}, last norm squared={norms[-1]}, "
              f"max quadrature error={max(errors):.3g}")
    print("Exact moment, continuation, obstruction and recovery checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled, without -O.")
    main()
