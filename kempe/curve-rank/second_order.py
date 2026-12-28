"""Exact quartic checks for second-order.md; only Python's standard library.

z = sqrt(6)*y, U = sqrt(6)*V.  Physical time is in [0,1].  Every quantity
computed below is rational, including the bounds for the dyadic example.
"""
from fractions import Fraction as Q
from itertools import product


LABELS = (-5, -2, 22)


def matrix(a, z):
    """The full Gram matrix a A + z K'/6, not just a scalar model."""
    off = (z - 10*a)/Q(6)
    return ((4*a, 0, off), (0, -(z + 5*a)/Q(3), 0), (off, 0, a))


def gram_checks(a, z):
    M = matrix(a, z)
    coeff = [0]*5
    for i, j in product(range(3), repeat=2):
        coeff[i+j] += M[i][j]
    assert coeff == [4*a, 0, -5*a, 0, a]
    assert 6*sum(c*c for row in M for c in row) == 152*a*a + z*z
    det = M[1][1]*(M[0][0]*M[2][2] - M[0][2]**2)
    assert 108*det == (z + 5*a)*(z + 2*a)*(z - 22*a)
    if a and not det:
        # One nonzero minor certifies rank exactly two.
        assert M[0][0]*M[1][1] or M[0][0]*M[2][2] - M[0][2]**2
    return det


def check_affine():
    """Exact arrival, full matrix speed and the normalized remainder."""
    count = 0
    for lam, exponent in product((Q(1, 3), Q(1), Q(3, 2)), (7, 8, 10, 13, 20, 32)):
        w = Q(2**exponent)
        U, speed = (w + 152*lam*lam/w)/2, (w - 152*lam*lam/w)/2
        assert U*U - speed*speed == 152*lam*lam
        for i, j in ((0, 1), (1, 0), (1, 2), (2, 1)):
            start, end = LABELS[i], LABELS[j]
            gap = abs(end - start)
            sign = 1 if end > start else -1
            drift = sign*lam*end
            duration = gap/(speed-drift)
            assert 0 < duration < 1 and speed > max(map(abs, LABELS))*lam
            assert start + sign*speed*duration == end*(1 + lam*duration)
            for k in range(5):
                t = k*duration/4
                z = start + sign*speed*t
                det = gram_checks(1 + lam*t, z)
                assert (det != 0) == (0 < k < 4)
            # The derivative matrix is constant up to the switch and then
            # belongs to the final branch, whose speed is below the budget.
            gram_checks(lam, sign*speed)
            gram_checks(lam, lam*end)
            assert 152*lam**2 + (lam*end)**2 < U**2
            remaining = U*(U*duration - gap)/6
            E = gap*drift/6
            assert remaining-E == gap*((U-speed)*(U+drift)+drift**2)/(6*(speed-drift))
            if exponent == 32:
                assert abs(remaining-E) < Q(1, 10**5)
            if i < j:
                assert E == lam * (-1 if i == 0 else 88)
            if (i, j) == (2, 1):
                assert E == 8*lam
            count += 1
    return count


def tied_cost(nodes, times):
    """Formula (6) at t=0,1; a=1 and a'=1,-1 respectively."""
    assert len(nodes) == len(times)+1
    lengths = [abs(y-x) for x, y in zip(nodes, nodes[1:])]
    total = sum(lengths)
    assert total == 27 and list(times) == sorted(times)
    elapsed, cost = 0, Q(0)
    for x, y, t, length in zip(nodes, nodes[1:], times, lengths):
        offset = elapsed - t*total
        cost += (1-2*t)*(y*y-x*x + 2*offset*length + length*length)/Q(12)
        elapsed += length
    return cost


def check_ties():
    direct = (LABELS[0], LABELS[2])
    costs = [tied_cost(direct, (0,)), tied_cost(direct, (1,)),
             tied_cost(LABELS, (0, 0)), tied_cost(LABELS, (0, 1)),
             tied_cost(LABELS, (1, 1))]
    assert costs == [99, Q(45, 2), 99, 7, Q(45, 2)]
    return costs


def check_drifting_tie(U, p):
    """a(t)=1+t(1-t)+p*t/U, 0<=p<=40, p=sqrt(6)*theta.

    For a crossing of duration l, the required displacement in z is
    22*a(t+l)+2*a(t). It is concave in the start time t, hence at least
    the smaller endpoint cost, attained at t=0 or t=1-l. We bound the
    normalized optimum from below there and exhibit two feasible schedules.
    """
    assert U >= 384 and 0 <= p <= 40
    U = Q(U)
    h = 24/U
    # If l>=2*h, normalized cost >=4*U. Otherwise h<=l<=2*h, so that
    # l*(1-l)>=h*(1-2*h) and 24-2*l>=24-4*h. Convert the endpoint costs.
    lower = min(4*U, 88*(1-2*h), 8*(1-2*h)+(4-2*h/3)*p)
    # |a'|<=2, so every speed up to this value is feasible in z.
    speed = U - 608/U
    assert speed**2 + 152*4 <= U**2

    def a(t):
        return 1+t*(1-t)+p*t/U

    left = 24/(speed-22*(1+p/U))
    right = (24+24*p/U)/(speed-2)
    for t, duration in ((Q(0), left), (1-right, right)):
        assert h <= duration <= 2*h
        travel = 22*a(t+duration)+2*a(t)
        assert 44 < travel/duration <= speed
    upper = U**2*(min(left, right)-h)/6
    expected = min(88, 8+4*p)
    assert lower <= expected <= upper
    if U >= 2**28:
        assert upper-lower < Q(1, 10000)


def segment(n):
    """Slope and intercept of b on [2^(-n-1),2^(-n)]."""
    return (1, Q(1, 2**n)) if n % 2 == 0 else (4, -Q(1, 2**n))


def dyadic(n, c):
    slope, intercept = segment(n)
    h = intercept/(c-slope)
    assert Q(1, 2**(n+1)) <= h <= Q(1, 2**n)
    assert slope*h+intercept == c*h
    U = 24/h
    assert U >= 384
    speed = U-2432/U
    # This bound holds on every linear piece, including at all unexamined scales.
    for derivative in (1, 4):
        gram_checks(derivative, speed)
        assert speed**2 + 152*derivative**2 <= U**2
        assert speed > 22*derivative
    # At h the test trajectory is still behind label 3. Solve the next
    # intersection exactly; the trajectory need not be time optimal.
    assert -2+speed*h < 22*(1+c*h)
    for k in range(n, -1, -1):
        d, b = segment(k)
        t = (24+22*b)/(speed-22*d)
        if Q(1, 2**(k+1)) <= t <= Q(1, 2**k):
            break
    else:
        raise AssertionError("No crossing by time 1")
    assert h < t < 1 and gram_checks(1 + d*t + b, -2 + speed*t) == 0
    candidate = U**2*(t-h)/6
    lower = 88*c
    upper = (88*c+9728/U)/(1-88/U-2432/U**2)
    assert lower <= candidate <= upper
    if n >= 20:
        assert upper-lower < Q(2, 1000)
    return lower, upper


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for z in LABELS:
        assert not gram_checks(Q(1), Q(z))
    print(f"PASS: {check_affine()} exact affine switches. Corrections for slope 1: 88, 8, -1.")
    costs = check_ties()
    print("PASS: ordered costs (start, end, both start, split, both end):",
          ", ".join(map(str, costs)))
    for exponent, p in product((9, 16, 28), range(41)):
        check_drifting_tie(2**exponent, p)
    print("PASS: 123 moving-target bounds; crossover at sqrt(6)*theta=20.")
    choices = (Q(2), Q(9, 4), Q(5, 2), Q(11, 4), Q(3))
    for n, c in product(range(4, 33), choices):
        dyadic(n, c)
    print("PASS: 145 dyadic finite-speed certificates.")
    for n in (30, 31):
        lower, upper = dyadic(n, Q(2 + n%2))
        rounded = -((-10**6*upper)//1)
        print(f"h=2^-{n}: {lower} <= normalized remainder <= "
              f"{rounded//10**6}.{rounded%10**6:06d} (outward rounding)")


if __name__ == "__main__":
    main()
