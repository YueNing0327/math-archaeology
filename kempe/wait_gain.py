"""Exact gain checks for reflected-wait.md, using only the standard library.

    python -B kempe/wait_gain.py

The comparison fixes the complex baseline. Work with squared gains, so the
suggested frequencies need not be rational. Floats are only used for display.
"""
from fractions import Fraction as Q
from math import sqrt

if __package__:
    from .reflected_wait import Gaussian as C, exponential, observe, recover, I, ONE
else:
    from reflected_wait import Gaussian as C, exponential, observe, recover, I, ONE


def read(means, omega):
    return observe([exponential(t) for t in means], omega)


def three():
    baseline = C(Q(-2, 10), Q(-1, 10))
    contrast = {2: C(0, Q(-2, 5))}
    assert read([1, 2, 1], 1) == (baseline, contrast)
    assert contrast[2]/baseline == C(Q(4, 5), Q(8, 5))
    z, means = recover(3, 1, baseline, contrast)
    assert z[0] == I and z[0]*z[1] == C(Q(-4, 5), Q(-3, 5))
    assert baseline.conj()/baseline == C(Q(3, 5), Q(-4, 5))
    assert means == [1, 2, 1]
    print("Three-station inversion:", *means)


def sine(x):
    return 2*x/(1+x*x)


def two_blocks(n, omega, tau, step, background):
    """Within [1,2], compare two exact permutations, not a rounded rotation."""
    x = omega*tau
    c = (1-x*x)/(1+x*x)
    velocities = [0, c, 1, -1, -c, 0]
    # Set tan(delta_angle/2) = velocity * step/2 at each internal joint.
    # Then its derivative at step zero is precisely the desired velocity.
    angles = [v*step/2 for v in velocities]
    altered = []
    for u, v in zip(angles, angles[1:]):
        y = (v-u)/(1+u*v)
        altered.append((x+y)/(omega*(1-x*y)))
    assert all(1 <= t <= 2 for t in altered)
    rest = [background]*(n-11)
    left = altered+[background]+[tau]*5+rest
    right = [tau]*5+[background]+altered+rest
    assert sorted(left) == sorted(right)
    B, first = read(left, omega)
    other, second = read(right, omega)
    assert B == other
    diff = {j: (first[j]-second[j]).norm2() for j in first}
    assert {j for j, v in diff.items() if v} == {2, 4, 8, 10}
    # 4 sinh^2(log(t/u)/2)=(t-u)^2/(tu); its infinitesimal gain
    # agrees with that of the actual log and avoids taking a numerical log.
    response = max((t-u)**2/(t*u) for t, u in zip(left, right))
    floor = min(sine(omega), sine(2*omega))
    assert response*B.norm2()*floor**4 <= 4*max(diff.values())
    # Differentiate (2) directly at the common unperturbed chain.
    # Baseline derivatives cancel because every finite pair is a permutation.
    joint = velocities+[0]+[-v for v in velocities[1:]]+[0]*(n-11)
    means = [tau]*5+[background]+[tau]*5+rest
    base, _ = read(means, omega)
    z = ONE
    slope, sensor2 = 0, 0
    for j, t in enumerate(means, 1):
        value = omega*t
        next_z = z*C(1, value)/C(1, -value)
        slope = max(slope, abs(joint[j]-joint[j-1])/sine(value))
        if j % 2 == 0:
            change = I*base*(C(joint[j-1])*z-C(joint[j])*next_z)
            expected = base.norm2()*sine(x)**2 if j in (2, 4, 8, 10) else 0
            assert change.norm2() == expected
            sensor2 = max(sensor2, expected)
        z = next_z
    assert slope == 2/sine(x)
    gain2 = slope*slope/sensor2
    assert gain2 == (1+x*x)**14*(1+(background*omega)**2)**(n-10)/(4*x**4)
    return abs(response/(max(diff.values())*gain2)-1)


def frequency(n, y, ratio):
    """y=(omega*b)^2, ratio=(b/a)^2. All four entries are squared gains."""
    assert y > 0 and ratio >= 1
    baseline2 = 1/(1+y)**n
    c2 = 4*y/ratio/(1+y)**2
    upper2 = 4/(baseline2*c2**2)
    same2 = (1+y)**(n+4)/(4*y*y)
    mixed2 = ratio**2*(1+y/ratio)**14*(1+y)**(n-10)/(4*y*y)
    reduced2 = ratio**2*(1+y)**(n-10)/(4*y*y)
    assert same2 <= upper2 and reduced2 <= mixed2 <= upper2
    # A few explicit heterogeneous permutations with the same baseline.
    for width in (0, 1, n//2, n-1, n):
        actual2 = 1/((1+y/ratio)**width*(1+y)**(n-width))
        assert actual2 >= baseline2
    return upper2, same2, mixed2, reduced2


def check_scales():
    # a=1,b=2. Fixed omega=1/b is compared with two decreasing schedules.
    ratio = Q(4)
    print("N   fixed lower   x^2=1/N upper   x^2=2/N upper   all-freq lower")
    for n in (11, 12, 13, 16, 32, 64, 128, 256):
        opt = Q(2, n+2)
        lo = Q(n+2, 4)**2*(1+opt)**(n+4)
        assert frequency(n, opt, ratio)[1] == lo
        if n > 12:
            ystar = Q(2, n-12)
            mixed_lo = (ratio*(n-12)/4)**2*(1+ystar)**(n-10)
            assert frequency(n, ystar, ratio)[3] == mixed_lo
        else:
            mixed_lo = 0
        rows = []
        for y in (Q(1), Q(1, n), Q(2, n), opt, Q(1, 10**4), Q(10**4)):
            bounds = frequency(n, y, ratio)
            assert lo <= bounds[1] and mixed_lo <= bounds[3]
            rows.append(bounds)
        assert rows[0][1] == 2**(n+2)
        assert rows[1][0] == (ratio*n/2)**2*(1+Q(1, n))**(n+4)
        assert rows[2][0] == (ratio*n/4)**2*(1+Q(2, n))**(n+4)
        print(f"{n:3d} {sqrt(rows[0][1]):13.5g} {sqrt(rows[1][0]):15.6f}"
              f" {sqrt(rows[2][0]):15.6f} {sqrt(max(lo, mixed_lo)):16.6f}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    three()
    count = 0
    for n in (11, 12, 16):
        for omega in (Q(1, 5), Q(1), Q(4)):
            for tau in (Q(5, 4), Q(7, 4)):
                for step in (Q(1, 100), Q(-1, 100), Q(1, 10**7)):
                    for background in (tau, Q(2)):
                        relative = two_blocks(n, omega, tau, step, background)
                        if abs(step) < Q(1, 1000):
                            assert relative < Q(1, 10**5)
                        count += 1
    print(f"Exact block swaps, finite bounds and derivative checks: {count}.")
    check_scales()
