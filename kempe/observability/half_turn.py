"""Exact 37-station order reversal in half-turn.md (Python 3.11+, stdlib).

    python -B kempe/observability/half_turn.py

Only the optional proposal uses floating point. Angle brackets, all candidate
weights, and the strict improvement certificates are checked over Q. The block
order is part of the input: never sort it or replace it by balanced_sizes().
"""
from fractions import Fraction as F
from math import acos, cos, factorial, pi, sin

if __package__:
    from . import cycles, tree
else:
    import cycles
    import tree


GROUPED = (6, 6, 5, 5, 5, 5, 5)
SEPARATED = (6, 5, 6, 5, 5, 5, 5)
UNIT_Q = (1,)*7
INTEGER_D = (3, -1, 3, 0, 1, 1, 0)


def parameters(sizes):
    if (len(sizes) < 3 or len(sizes) % 2 == 0 or min(sizes) < 2
            or any(type(h) is not int for h in sizes) or max(sizes)-min(sizes) > 1):
        raise ValueError("Use an odd number >= 3 of balanced blocks of size >= 2")
    heights = tuple(F(h-1, 2) for h in sizes)
    costs = tuple(F(h**3-h, 12) for h in sizes)
    return heights, costs


def angle_cosines(sizes):
    heights, _ = parameters(sizes)
    return tuple((a*a+c*c-1)/(2*a*c)
                 for a, c in zip(heights, heights[1:]+heights[:1]))


def cos_partial(x, last):
    """Alternating Taylor polynomial through degree 2*last, for 0 < x < 1."""
    assert 0 < x < 1 and type(x) is F
    return sum((-1)**i * x**(2*i)/factorial(2*i) for i in range(last+1))


def check_angles():
    # Coarse intervals from the text, and finer intervals certifying the
    # rounded totals in degrees. Entries are rationals, not float literals.
    ss, sl, ll = F(7, 8), F(37, 40), F(23, 25)
    assert angle_cosines(GROUPED) == (ll, sl, ss, ss, ss, ss, sl)
    assert angle_cosines(SEPARATED) == (sl, sl, sl, ss, ss, ss, sl)
    angles = {}
    for value, low, high, digit in (
            (ss, 505, 506, 50536051),
            (sl, 389, 391, 38976073),
            (ll, 402, 403, 40271584)):
        a, c = F(low, 1000), F(high, 1000)
        assert cos_partial(a, 3) > value > cos_partial(c, 4)
        left, right = F(digit, 10**8), F(digit+1, 10**8)
        assert a < left < right < c
        assert cos_partial(left, 7) > value > cos_partial(right, 6)
        angles[value] = left, right
    # pi/4 = atan(1/2)+atan(1/3): alternating truncations on opposite sides.
    pi_low, pi_high = cycles.pi_bound(16), cycles.pi_bound(17)
    for sizes, hundredths, wins in ((GROUPED, 18356, False), (SEPARATED, 17619, True)):
        bounds = [angles[c] for c in angle_cosines(sizes)]
        lo, hi = (sum(values) for values in zip(*bounds))
        assert hi < pi_low if wins else lo > pi_high
        assert (F(2*hundredths-1, 200) < 180*lo/pi_high
                < 180*hi/pi_low < F(2*hundredths+1, 200))
        status = "improvable" if wins else "no strict improvement"
        print(f"{sizes}: angle sum rounds to {hundredths//100}.{hundredths%100:02d} deg; "
              f"{status} with these block sums.")


def proposal(sizes, denominator=8):
    """Section 3 proposal; divide by q[0], round, and restore sum(q)=sum(d).

    This only suggests candidates. Rounding can lose strict positivity.
    Use certify() with a rational step and gain to test an actual candidate.
    """
    if type(denominator) is not int or denominator < 1:
        raise ValueError("Use a positive integer denominator")
    amplitudes, _ = parameters(sizes)
    a = [float(y) for y in amplitudes]
    cosines = [float(c) for c in angle_cosines(sizes)]
    theta = [acos(c) for c in cosines]
    b = len(sizes)
    extra = (pi-sum(theta))/b
    if extra <= 0:
        raise ValueError("No positive angle slack in this numerical proposal")
    omega = [t+extra for t in theta]
    q = [1/(a[i]*a[(i+1) % b]*sin(t)) for i, t in enumerate(omega)]
    delta = sum(2*(c-cos(t))/sin(t) for c, t in zip(cosines, omega))/b
    cot = [cos(t)/sin(t) for t in omega]
    d = [a[i]**2*(q[i-1]+q[i])-cot[i-1]-cot[i]-delta for i in range(b)]
    bridges = [max(1, round(denominator*x/q[0])) for x in q]
    shifts = [round(denominator*x/q[0]) for x in d]
    shifts[-1] += sum(bridges)-sum(shifts)
    return tuple(tuple(F(x, denominator) for x in row) for row in (bridges, shifts))


def certify(sizes, q, d, epsilon, gain):
    """Rational strict certificate for any proposed q,d, in given block order.

    gain is a relative gain in *squared* response over 1/C. This checks the
    unnormalised Laplacian against (1+gain)I, then checks its full inertia.
    """
    a, costs = parameters(sizes)
    q, d = tuple(map(F, q)), tuple(map(F, d))
    eps, gain = F(epsilon), F(gain)
    b = len(sizes)
    if (len(q) != b or len(d) != b or sum(q) != sum(d) or min(q) <= 0
            or eps <= 0 or gain < 0):
        raise ValueError("Invalid bridge, redistribution, step or gain")
    ramp = [[F(0)]*b for _ in range(b)]
    raw = []
    for i, h in enumerate(sizes):
        j = (i+1) % b
        ramp[i][i] = a[i]**2*(q[i-1]+q[i])-d[i]
        ramp[i][j] = ramp[j][i] = q[i]*a[i]*a[j]
        multiplier = 1-eps*d[i]/costs[i]
        raw.extend(F(k*(h-k), 2)*multiplier for k in range(1, h))
        raw.append(eps*q[i])
    n, cost = sum(sizes), sum(costs)
    assert len(raw) == n and min(raw) > 0 and sum(raw) == cost
    assert 1/cost == cycles.forest_value(n, b)
    assert tree.inertia(ramp) == (0, 0, b)
    # Within each specified block use consecutive-difference basis vectors.
    # This is the check that the priors do not have to be changed.
    assert cycles.restricted_positive(raw, sizes, 1+gain)
    signs = cycles.cycle_inertia(raw, 1+gain)
    assert signs == (b, 0, n-b)
    print(f"q={','.join(map(str, q))}; d={','.join(map(str, d))}; epsilon={eps}")
    print(f"  cost {cost}; ramp positive dim {b}; block restriction positive dim {n-b}; "
          f"full inertia {signs}; squared response > (1+{gain})/{cost}")
    return tuple(w/cost for w in raw)


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions; run without -O.")
    check_angles()
    assert sum(parameters(GROUPED)[1]) == sum(parameters(SEPARATED)[1]) == 85
    assert cycles.sturm_compare(37, 7) == 1  # equal wins if the priors are free
    # Main witness: integer redistributions, without using any float premise.
    weights = certify(SEPARATED, UNIT_Q, INTEGER_D, F(1, 100), F(6, 10**6))
    assert sum(weights) == 1 and weights[-1] == F(1, 8500)
    # A finer proposal, then a genuinely nonuniform bridge example.
    fine_d = tuple(F(x, 8) for x in (26, -10, 26, -1, 8, 8, -1))
    certify(SEPARATED, UNIT_Q, fine_d, F(1, 32), F(4, 10**5))
    certify(SEPARATED, (3, 3, 3, 4, 4, 4, 3), (10, -2, 10, 0, 3, 3, 0),
            F(1, 300), F(6, 10**6))
    # Confirm the rounded formula recovers the first two exact candidates.
    assert proposal(SEPARATED, 1) == (UNIT_Q, INTEGER_D)
    assert proposal(SEPARATED, 8) == (UNIT_Q, fine_d)
    print("PASS: rational certificates and numerical proposal cross-check.")


if __name__ == "__main__":
    check()
