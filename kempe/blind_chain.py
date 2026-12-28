"""Certify an ordered three-cell example using only incomplete observations.

This exact, exhaustive checker is for small chains. Unlike read_order.py it
does not take a list of ratios. Inputs are rationals. Only display uses floats.
See read-order.md and one-missing.md for assumptions and the error budget.
"""
from fractions import Fraction as Q
from itertools import permutations

if __package__:
    from . import one_missing as clock
else:
    import one_missing as clock


def refine(box, coeffs, error):
    """Retain endpoints of certified opposite signs; avoid decisions near zero."""
    a, b = box
    left = clock.value(coeffs, a)
    right = clock.value(coeffs, b)
    assert left*right < 0 and min(abs(left), abs(right)) > error
    for _ in range(14):
        x, y = (3*a+b)/4, (a+3*b)/4
        for u in (x, (a+b)/2, y):
            v = clock.value(coeffs, u)
            if abs(v) <= error:
                continue
            if v*left > 0:
                a = u
            else:
                b = u
    assert a < b and clock.value(coeffs, a)*clock.value(coeffs, b) < 0
    assert all(abs(clock.value(coeffs, x)) > error for x in (a,b))
    return a, b


def input_point(angle):
    """Normalize via e^(i angle/2) divided by its conjugate, exactly unit."""
    a,b = clock.unit(angle/2)
    q = a*a + b*b
    return (a*a-b*b)/q, 2*a*b/q


def reading_interval(angle, angle_error, boxes, lengths):
    """All compatible horizontal readings in this order lie in [x-e,x+e]."""
    u,v = input_point(angle)
    assert u*u+v*v == 1
    # exact angle -> exact unit vector at printed angle -> normalized pair
    dw = angle_error*(clock.PI+clock.PI_ERROR)/180 + 2*clock.UNIT_ERROR/(1-clock.UNIT_ERROR)
    z = (Q(1),Q(0))
    x = e = dz = Q(0)

    for (a,b),h in zip(boxes, lengths, strict=True):
        assert 0 < a <= b < 1 and h > 0
        r,dr = (a+b)/2, (b-a)/2
        denom = 1+2*r*u+r*r
        step = ((u*(1+r*r)+2*r)/denom, (1-r*r)*v/denom)
        prev = z
        z = clock.multiply(prev, step)
        assert z[0]**2+z[1]**2 == 1
        x += h*(z[0]-r*prev[0])/(1+r)
        # |dz_r/dpsi| <= (1+b)/(1-b); |dz_r/dr| <= 2/(1-b^2).
        # For a chord rather than angle error the former follows by subtraction.
        dstep = dw*(1+b)/(1-b)+2*dr/(1-b*b)
        # j contributes h * Zprev * (z_r-r)/(1+r).
        e += h*(dz + dstep/(1+a) + 2*dr/(1+a)**2)
        dz += dstep
    return x,e


def identify(rows, angle_error, read_error, lengths):
    """Return missing index, ratio boxes, surviving orders and rejection gaps.

    This is a necessary-condition filter. A survivor need not be realizable.
    Ratios whose boxes do not separate are not assigned a spurious order.
    """
    n = len(rows)
    assert n == len(lengths) and angle_error >= 0 and read_error >= 0
    rows = sorted(rows)
    angles = [a for a,_ in rows]
    if not all(Q(0) <= x <= 180 for x in angles):
        raise ValueError("angles must be in [0,180] degrees")
    if any(x+2*angle_error >= y for x,y in zip(angles,angles[1:])):
        raise ValueError("cannot certify observation order")
    j, initial = clock.solve(angles, angle_error, show=False)
    if j is None or len(initial) != n:
        raise ValueError("cannot separate the missing index and all ratios")

    trial = clock.candidates(angles)[0][j]
    coeffs = clock.ratio_polynomial(angles[:j]+[trial]+angles[j:])
    bound = clock.coefficient_error(n, angle_error)
    boxes = [refine(box, coeffs, bound) for box in initial]
    if not all(0 < a < b < 1 for a,b in boxes):
        raise ValueError("cannot separate boundary ratios")
    survivors, excluded = [], {}
    for order in permutations(range(n)):
        seq = [boxes[i] for i in order]
        gap = max(abs(x-y)-e-read_error for alpha,y in rows
                  for x,e in [reading_interval(alpha, angle_error, seq, lengths)])
        if gap > 0:
            excluded[order] = gap
        else:
            survivors.append(order)
    return j, boxes, survivors, excluded


def counterexample():
    # The equal-step test can accept a wrong candidate beyond the span 9.
    ratios = [Q(1,2), Q(1,6), Q(10,11), Q(3,4)]
    h = [1+Q(3-i,16) for i in range(4)]
    def test(t):
        y = Q(0)
        for r, height in reversed(list(zip(ratios,h))):
            y = height+(r-t)/(1-r*t)*(y-height)
        return y
    assert test(ratios[0]) == test(ratios[-1]) == h[0]
    print("Beyond 9: both 1/2 and 3/4 pass the first equal-step test.")


def example():
    clock.check_constants()
    angles = list(map(Q, ("41.422178", "108.835366", "148.764470", "171.351282")))
    data = list(map(Q, ("0.875575", "-0.872375", "-0.436667", "-0.606562")))
    da, dx = Q(1,10**6), Q(1,10**5)
    lengths = (Q(9,8), Q(17,16), Q(1))
    rows = list(zip(angles, data))
    # Blind inference first. The true ratios are not passed in.

    results = []
    for omitted in range(4):
        trial = rows[:omitted]+rows[omitted+1:]
        j, boxes, fits, excluded = identify(trial, da, dx, lengths)
        assert j == omitted and len(fits) == 1 and len(excluded) == 5
        results.append([boxes[i] for i in fits[0]])
        print(f"Omitted {j}, surviving order (sorted indices): {fits[0]}; "
              f"other five excluded by >= {float(min(excluded.values())):.4g} (rounded).")
        if j == 2:
            for a,b in results[-1]:
                print("  ",a,b, f"~ ({float(a):.8f}, {float(b):.8f})")
    # A separate witness proves compatibility of all four rounded observations.
    truth = (Q(2,3), Q(1,4), Q(1,2))
    assert all(a < r < b and b-a < Q(1,10000)
               for boxes in results for (a,b),r in zip(boxes, truth))
    for i,(alpha,y) in enumerate(rows):
        assert clock.event_sign(alpha-da,truth) == (-1)**i
        assert clock.event_sign(alpha+da,truth) == -(-1)**i
        x,e = reading_interval(alpha,da,[(r,r) for r in truth],lengths)
        assert abs(x-y)+e <= dx
    print("All four records have a common witness; all ratio widths < 1/10000.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    example()
    counterexample()
