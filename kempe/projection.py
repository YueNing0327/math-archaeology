"""Checks for projection.md; run as python -B kempe/projection.py.

The horizontal calibration tests use rational points on the unit circle.
Floating-point diagnostics below separately exercise angle inversion near
the threshold and the conditioning of a deliberately omitted response.
"""

from fractions import Fraction as Q
from itertools import combinations, permutations
from math import asin, atan, cos, pi, sin, tan


def multiply(z, w):
    a, b = z
    c, d = w
    return a*c - b*d, a*d + b*c


def direction(tangent_half):
    x = tangent_half
    return (1-x*x)/(1+x*x), 2*x/(1+x*x)


def ratios(values):
    return [(1-q)/(1+q) for q in values]


def exact_measurements(values, u):
    """The controls are q's and u = tan(psi/4), all fractions."""
    n = len(values)
    c, s = direction(u)
    t = s / c
    assert direction(t) == multiply((c, s), (c, s))
    z = (Q(1), Q(0))
    coefficients = []
    partial_sines = [s]
    for q, r in zip(values, ratios(values)):
        previous = z
        z = multiply(z, direction(q*t))
        # Local cell displacement h * (Z_j - r_j Z_{j-1})/(1+r_j).
        coefficients.append((z[0]-r*previous[0])/(1+r))
        partial_sines.append(multiply((c, s), z)[1])
    height, increment = Q(5, 3), Q(1, 7)
    base = sum(height*x for x in coefficients)
    probes = [sum((height+(increment if j == i else 0))*x
                  for j, x in enumerate(coefficients)) for i in range(n)]
    responses = tuple((y-base)/increment for y in probes)
    assert sum(responses) == base/height
    assert height*sum(probes)/(n*height+increment) == base
    for j in range(n):
        assert responses[j] == (partial_sines[j+1]-partial_sines[j])/(2*s)
        assert base/height - sum(responses[:j]+responses[j+1:]) == responses[j]
    return responses


def maximum_change(left, right):
    return max(abs(x-y) for x, y in zip(left, right))


def check_list(values):
    n = len(values)
    delta = min(abs(a-b) for a, b in combinations(sorted(set(values)), 2))
    u = Q(1, 16*n)
    while 12*n*(4*u)**2 > delta:
        u /= 2
    assert 4*u <= Q(1, 2*n)
    c, s = direction(u)
    gap = min(values)*delta*s*(2*s*c)
    # The exact trigonometric constant in (4), replacing psi by 4*u only
    # in its explicit linear factor, not inside sine or cosine.
    axis = (Q(1), Q(0))
    for _ in range(2*n+1):
        axis = multiply(axis, (c, s))
    cosine, sine = axis
    assert cosine > 0
    budget = 2*c/cosine * (1+(n-1)*4*u*sine/cosine)
    by_prefix = {}
    tables = {}
    codes = set()
    for order in sorted(set(permutations(values))):
        data = exact_measurements(order, u)
        tables[order] = data
        assert data[1::2] not in codes
        codes.add(data[1::2])
        for j in range(1, n, 2):
            prefix, pair = order[:j-1], order[j-1:j+1]
            test = by_prefix.setdefault(prefix, {})
            assert test.setdefault(pair, data[j]) == data[j]
    separations = [abs(x-y) for test in by_prefix.values()
                   for x, y in combinations(test.values(), 2)]
    assert min(separations) >= gap
    for a, b in combinations(tables, 2):
        assert maximum_change(ratios(a), ratios(b)) <= (
            budget * maximum_change(tables[a], tables[b]))
    print(f"N={n}: {len(codes)} permutations; {len(separations)} exact pair gaps, "
          f"smallest {float(min(separations)):.6g} >= {float(gap):.6g}")


def generic_angle_check():
    values = (Q(1, 5), Q(1, 2), Q(3, 4))
    n = len(values)
    representatives = {}
    for order in permutations(values):
        for j in range(n):
            representatives.setdefault((tuple(sorted(order[:j])), order[j]), (order, j))
    count = len(representatives)
    grid = n*count*(count-1)//2+1
    best = Q(0)
    for k in range(1, grid+1):
        u = Q(k, grid+1)
        data = {order: exact_measurements(order, u) for order in permutations(values)}
        scores = sorted(data[order][j] for order, j in representatives.values())
        best = max(best, min(b-a for a, b in zip(scores, scores[1:])))
    assert best > 0
    print(f"Generic angle: separated {count} response functions on a {grid}-angle grid.")


def horizontal(angles, psi):
    phase = psi/2
    output = []
    for theta in angles:
        output.append((sin(phase+theta)-sin(phase))/(2*sin(psi/2)))
        phase += theta
    return output


def invert(data, psi):
    assert 0 < psi <= pi/(2*len(data)+1)
    current = psi/2
    total = sin(current)
    recovered = []
    for value in data:
        total += 2*sin(psi/2)*value
        after = asin(total)
        q = tan((after-current)/2)/tan(psi/2)
        assert 0 < q < 1
        recovered.append((1-q)/(1+q))
        current = after
    return recovered


def noise_check(n):
    psi = 1/(2*n)
    common = 1e-4*psi
    step = 1e-8
    clean = horizontal([common]*n, psi)
    reference = invert(clean, psi)
    true_q = tan(common/2)/tan(psi/2)
    assert maximum_change(reference, ratios([true_q]*n)) < 1e-10
    gains = []
    for omitted in range(n):
        perturbed = [x+step for x in clean]
        perturbed[omitted] -= n*step
        assert abs(sum(perturbed)-sum(clean)) < 1e-13
        gains.append(maximum_change(reference, invert(perturbed, psi))/step)
    assert all(abs(gain/(2*(n-1))-1) < 0.001 for gain in gains)
    all_marked = [x+(-1)**i*step for i, x in enumerate(clean)]
    full_gain = maximum_change(reference, invert(all_marked, psi))/step
    assert full_gain < 3*2**0.5
    print(f"N={n}: normalized gain with all tags {full_gain:.5f}; "
          f"with one omitted [{min(gains):.5f}, {max(gains):.5f}]")


def collision_checks():
    n, psi = 5, 0.4
    assert psi > pi/(2*n+1)
    mid = (pi/2 - psi/2)/n
    left = horizontal([mid]*(n-1)+[mid-0.01], psi)
    right = horizontal([mid]*(n-1)+[mid+0.01], psi)
    assert maximum_change(left, right) < 1e-13
    # The same obstruction persists with the final complex direction known
    # if the turning point can already occur in prefix n-1.
    mid = (pi/2 - psi/2)/(n-1)
    assert mid+0.01 < psi
    left = horizontal([mid]*(n-2)+[mid-0.01, mid+0.01], psi)
    right = horizontal([mid]*(n-2)+[mid+0.01, mid-0.01], psi)
    assert maximum_change(left, right) < 1e-13

    # Even a small preselected angle can hide a particular three-cell order.
    psi = 0.1
    gamma, a, b = psi/2, 0.02, 0.04
    c = asin(sin(gamma+b)+sin(gamma+a+b)-sin(gamma+a)) - gamma - b
    assert 0 < a < b < c < psi
    original = horizontal((a, b, c), psi)
    shifted = horizontal((b, c, a), psi)
    assert abs(original[1]-shifted[1]) < 1e-13
    assert abs(sum(original)-sum(shifted)) < 1e-13
    assert abs(original[0]-shifted[0]) > 0.1
    print("Both angle thresholds and the preselected-angle triple: examples checked.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use ordinary Python with assertions enabled.")
    check_list(tuple(Q(i, 6) for i in range(1, 6)))
    check_list((Q(1, 4), Q(1, 2), Q(1, 2), Q(3, 4), Q(3, 4)))
    generic_angle_check()
    for size in (2, 4, 8, 16, 32):
        noise_check(size)
    collision_checks()
