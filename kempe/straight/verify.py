"""Exact spot checks for the one-sided linkage and shared profile theorem. Stdlib only."""
from fractions import Fraction as F
from itertools import product
from math import sqrt, dist


def sign(x):
    return (x > 0) - (x < 0)


def slack(D, p, h, w, t):
    # Formula (1). Its sign compares paired poses against the central height.
    return (1 - p*p)*(D*D - w*w) - 2*abs(p)*h*w - t - (h*w)**2/t


def circle_sign(D, p, h, w, t):
    """Use the two initial radii directly, without the reciprocal criterion."""
    a_squared = D*D - w*w - t
    assert a_squared > 0
    s = a_squared + w*w
    left_squared = (1 + p)**2 * D*D + h*h
    right_squared = (1 - p)**2 * D*D + h*h
    dot = (left_squared - right_squared) / 4
    r_squared = (left_squared + right_squared) / 2 - s
    determinant_squared = s*r_squared - dot**2
    if determinant_squared < 0:
        return -1
    # X=(dot*v + sqrt(determinant_squared)*perp(v))/s is the higher solution.
    return sign(a_squared*determinant_squared - (h*s + w*abs(dot - p*s))**2)


def measured_contact(D, p, h, w, t):
    """Independently intersect the original circles and recover the contact height."""
    a = sqrt(D*D - w*w - t)
    radius_left = sqrt((1+p)**2*D*D + h*h)
    radius_right = sqrt((1-p)**2*D*D + h*h)
    heights = []
    for y in (-w, w):
        left = (-a, -y)
        right = (a, y)
        base = dist(left, right)
        foot = (radius_left**2 - radius_right**2 + base**2) / (2*base)
        altitude = sqrt(radius_left**2 - foot**2)
        ex, ey = (2*a/base, 2*y/base)
        point = (left[0] + foot*ex - altitude*ey, left[1] + foot*ey + altitude*ex)
        assert abs(dist(left, point) - radius_left) < 1e-11
        assert abs(dist(right, point) - radius_right) < 1e-11
        heights.append(point[1] - p*y)
    return min(heights)


def paired_checks():
    count = 0
    outcomes = set()
    for D, p, h, w, t in product(
            [F(2), F(3), F(4)], [F(i, 4) for i in range(-3, 4)],
            [F(i, 2) for i in range(1, 12)], [F(i, 4) for i in range(1, 9)],
            [F(i, 4) for i in range(1, 33)]):
        if D*D <= t + w*w:
            continue
        result = circle_sign(D, p, h, w, t)
        assert result == sign(slack(D, p, h, w, t))
        outcomes.add(result)
        count += 1
    assert outcomes == {-1, 0, 1}
    print(f"paired circle comparisons: {count}")


def angular_checks():
    # z = tan(abs(phi)/2); cos and sin are rational for rational z.
    D = F(3)
    count = 0
    for p, h in product([F(i, 10) for i in range(10)], [F(i, 4) for i in range(1, 22)]):
        outcomes = []
        for z in [F(i, 25) for i in range(1, 26)]:
            w = 2*z/(1+z*z)
            t = 8*z*z/(1+z*z)
            outcomes.append(circle_sign(D, p, h, w, t))
            count += 1
        assert (min(outcomes) >= 0) == ((h/4 + abs(p))**2 + p*p <= 1)
    print(f"Fig. 4 angular comparisons: {count}")
    p, h = F(1, 10), F(71, 20)
    for z, expected in [(F(1), F(19, 320)), (F(3, 2), -F(2239, 33800)), (F(2), F(963, 20000))]:
        w, t = 2*z/(1+z*z), 8*z*z/(1+z*z)
        assert slack(D, p, h, w, t) == expected
        assert circle_sign(D, p, h, w, t) == sign(expected)
        delta = measured_contact(D, p, h, w, t) - h
        assert sign(delta) == sign(expected)
        print(f"z={z}: exact margin {expected}; reconstructed height minus h {delta:+.10f}")


def robust_checks():
    D, p, h, m = F(3), F(1, 4), F(5, 2), F(2)
    W, T = F(1), F(5, 2)
    assert (1-p*p)*(D*D-W*W) == (m+1/m+2*abs(p))*h*W
    assert T == h*W
    count = 0
    for w, factor in product([F(i, 100) for i in range(1, 101)],
                             [F(i, 20) for i in range(10, 41)]):
        t = factor*T*(w/W)**2
        result = circle_sign(D, p, h, w, t)
        assert result == (0 if w == W and factor in (1/m, m) else 1)
        count += 1
    print(f"elliptic-profile comparisons: {count}")
    vertices = [(F(0), F(4)), (F(1, 2), F(2))]
    for p, h in vertices:
        assert slack(D, p, h, W, h*W) == 0
    # At the lower bound one T works; at the upper bound this T separates
    # the disjoint intervals, as it is between the two reciprocal centers h_i W.
    T = F("2.81726")
    for w, expected in [(F("0.96211"), 1), (F("0.96212"), -1)]:
        assert 2*w < T < 4*w
        for p, h in vertices:
            assert circle_sign(D, p, h, w, T) == expected
            assert sign(slack(D, p, h, w, T)) == expected
    print("shared-profile optimum strictly between 0.96211 and 0.96212 (exact)")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O; checks use assertions.")
    paired_checks()
    angular_checks()
    robust_checks()
