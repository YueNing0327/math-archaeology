"""A second clock on the Liguine chain. Standard library only.

python -B kempe/slot_clock.py
"""
from fractions import Fraction as Q
from math import atan2, cos, fsum, pi, sin, sqrt
from random import Random


def positions(n_slots, r):
    """Yield (theta, weight) in ascending input angle; theta in radians."""
    if not (0 < r < 1 and n_slots >= 1):
        raise ValueError("require 0 < r < 1 and at least one slot")
    for i in range(n_slots + 1):
        goal = (2*i+1)*pi
        lo, hi = 0.0, pi
        for _ in range(60):
            th = (lo+hi)*0.5
            psi = 2*atan2((1+r)*sin(th/2), (1-r)*cos(th/2))
            if (2*n_slots+1)*th+psi < goal:
                lo = th
            else:
                hi = th
        th = (lo+hi)*0.5
        rate = (1-r*r)/((1-r)**2 + 4*r*sin(th/2)**2)
        yield th, 2*rate/(2*n_slots+1+rate)


def response(j, th, r):
    return cos(j*th)-r*cos((j-1)*th) if j else 1.0


def recover(readings, r):
    """Input in positions() order; returns [horizontal offset, e_1, ..., e_N]."""
    n = len(readings)-1
    rows = list(positions(n, r))
    return [fsum(v*w*response(j, th, r) for v, (th, w) in zip(readings, rows))
            * (2/(1-r*r) if j else 1) for j in range(n+1)]


def check_exact(n, r):
    def inner(i, j):
        return (r**(i+j)+r**abs(i-j))/2

    def basis(i):
        return [(i, Q(1)), (i-1, -r)] if i else [(0, Q(1))]

    for i in range(n+1):
        for j in range(n+1):
            gram = sum(a*b*inner(k,l) for k,a in basis(i) for l,b in basis(j))
            assert gram == (0 if i != j else (1-r*r)/2 if i else 1)
            # Multiply cos(i theta) by the readout multiplier, compare against
            # cos(j theta) with the ordinary uniform-angle inner product.
            value = (1+r*r)*inner(i,j)-r*(inner(i+1,j)+inner(abs(i-1),j))
            assert value == (1-r*r)*(int(i == j)+int(i+j == 0))/2


def sample(errors, theta, r):
    # Direct expansion in forward rod lengths, not by calling response().
    return (errors[0]-r*errors[1]
            + fsum((a-r*b)*cos(j*theta)
                   for j, (a, b) in enumerate(zip(errors[1:], errors[2:]+[0]), 1)))


def verify():
    rng = Random(1877)
    worst = 0
    count = 0
    for ratio in (Q(1, 9), Q(1, 2), Q(4, 5), Q(19, 20)):
        check_exact(24, ratio)
        r = float(ratio)
        for n in (1, 2, 4, 5, 8, 12, 24, 32):
            rows = list(positions(n, r))
            assert all(0 < th < pi and w > 0 for th, w in rows)
            assert all(a < b for (a, _), (b, _) in zip(rows, rows[1:]))
            assert max(abs(response(n+1, th, r)) for th, w in rows) < 1e-12
            assert response(n+1, 0, r) > 0
            for j in range(2*n+2):
                assert abs(fsum(w*cos(j*th) for th,w in rows)-r**j) < 1e-12

            for _ in range(8):
                errors = [rng.uniform(-1,1) for _ in rows]
                ys = [sample(errors, th, r) for th, w in rows]
                restored = recover(ys, r)
                worst = max(worst, max(abs(a-b) for a,b in zip(restored, errors)))
                obs_energy = fsum(y*y*w for y, (_,w) in zip(ys,rows))
                energy = errors[0]**2+(1-r*r)/2*fsum(a*a for a in errors[1:])
                assert abs(obs_energy-energy) < 1e-11
                radius = 1e-4
                noise = [rng.choice((-radius,radius)) for _ in rows]
                fitted = recover([a+b for a,b in zip(ys,noise)], r)
                diff = [a-b for a,b in zip(fitted, errors)]
                assert abs(diff[0]) <= radius+1e-11
                assert sqrt(fsum(x*x for x in diff[1:])) <= radius*sqrt(2/(1-r*r))+1e-11
                count += 1
    assert worst < 1e-11
    print("Exact orthogonality and clock conversion through order 24, four ratios.")
    print(f"{count} mixed-error recoveries; maximum absolute numerical error {worst:.3g}.")
    print("Five slots, r=1/2: angle (degrees), weight")
    for th, w in positions(5, 0.5):
        print(f"  {th*180/pi:10.6f}   {w:.8f}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify()
