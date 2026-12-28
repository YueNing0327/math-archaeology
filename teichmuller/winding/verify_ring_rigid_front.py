"""Finite exact checks for ring-rigid-front.md, Python 3.11+.

Run python -B verify_ring_rigid_front.py in this directory.
The finite grid and the stable examples are not an asymptotic proof.
"""
from fractions import Fraction as Q
from itertools import product

from verify_ring import UNIT
from verify_ring_next_center import Mirror, signs
from verify_ring_tilt import TILT, audit_stability, descend
from verify_winding import require


def algebra():
    # In (8) use t=(s/v)^(1/3) as a rational variable.  In (9)
    # the kernel identity, unlike its sign after summation, is termwise.
    midpoint = stieltjes = 0
    grid = [Q(n, 8) for n in range(1, 50)]
    for t in grid:
        if t == 1:
            continue
        residue = 1/(1-t*t)-Q(3, 2)/(1-t**3)
        require(residue == -(2*t+1)/(2*(t+1)*(t*t+t+1)),
                "nonsingular midpoint remainder")
        require(-Q(1, 2) <= residue < 0, "midpoint remainder bounds")
        midpoint += 1
    for x, y in product(grid, repeat=2):
        if x == y:
            continue
        for a in (Q(1, 8), Q(1), Q(19), Q(61, 4)):
            left = (1/(a+y)-1/(a+x))/(y-x)**2
            right = -(1/(y-x)-1/(y+a))/(a+x)**2
            require(left == right, "Stieltjes kernel")
            stieltjes += 1
    print(f"PASS: {midpoint} midpoint remainders and {stieltjes} resolvent identities.")


def comparison():
    # Parameterize fourth roots by rationals; choose X=A^(3/2)
    # with A a square, and test both signs of the displacement.
    count = 0
    for m in (3, 4, 8, 16):
        amplitude, scale = m*m, m**3
        for r, s in product(range(1, 25), repeat=2):
            if r == s:
                continue
            a, b = Q(r, 4), Q(s, 4)
            x, y = a**4-scale, b**4-scale
            if x < 0 or y < 0:
                continue
            ratio = a/b
            require(abs((ratio-1)/(y-x)) <= ratio/(scale+x) <= Q(1, scale),
                    "fourth-root difference")
            for direction in (-1, 1):
                u = direction*amplitude
                den = x-y+u*(1-ratio)
                require(abs(den/(x-y)-1) <= Q(1, m), "obstacle separation")
                linear = u*(ratio-1)/(x-y)**2
                error = 1/den-1/(x-y)-linear
                require(abs(error) <= 2*u*u*(ratio-1)**2/abs(x-y)**3,
                        "nonlinear error")
                count += 1
    # Check ordering of the exponents in L=1+log^2(k).
    require(6*Q(2, 3) == 4 and 1-30*Q(1, 3) == -9
            and 1-30*Q(2, 3) < -9 < -4, "tail separation")
    print(f"PASS: {count} comparisons of distances and nonlinear remainders.")


def force_check(mirror, bits, field, stable):
    """Check (13) against a new convolution after deletion, on both sides."""
    k, b, h, g = mirror.k, mirror.b, mirror.h, mirror.g
    active = [2*j+b-1 for j in range(1, h+1) if bits[j] == 1]
    counts = [0, 0]
    for a in active:
        j = (a-b+1)//2
        deleted = bits.copy()
        deleted[j] = -1
        new_field = mirror.field(signs(k, deleted))
        for eps in (1, -1):
            # Need a negative neighbor only on the side of the tested move.
            if not (1 <= j-eps <= h and bits[j-eps] == -1):
                continue
            p = a-eps

            def dipole(t):
                return eps*(g[t % k]-g[(t-2*eps) % k])

            force = g[(p-k//2) % k]
            for other in active:
                if other == a:
                    continue
                require((a-other-2*eps) % k != 0, "legal one-sided move")
                force += dipole(a-other)-dipole(a+other+1)
            exact = k*force-sum(g)
            require(2*exact == new_field[p]+new_field[p+1],
                    ("deleted force", k, j, eps))
            own_image = dipole(2*a+1)
            own = eps*(g[0]-g[2])-own_image
            require(2*(exact+k*own) == field[p]+field[p+1],
                    ("self and mirror signs", k, j, eps))
            if stable:
                # eps*(v-lambda) >= eps*P_eps(2y_i), before dropping O(1/k).
                # The field has error <= 3*k*(k+1) grid units, each kernel
                # entry <=3; the tilt is an exact rational.
                slack = eps*(exact-k*own_image-k*UNIT*TILT)
                require(slack > 3*k*(k+1)+6*k, ("move sign", k, j, eps))
            counts[int(eps < 0)] += 1
    return counts


def forces():
    tests = 0
    for k in (33, 35):
        mirror = Mirror(k)
        for word in product((-1, 1), repeat=mirror.h):
            bits = [0, *word]
            field = mirror.field(signs(k, bits))
            tests += sum(force_check(mirror, bits, field, False))
    print(f"PASS: {tests} deleted-force comparisons in all 512 mirror words.")

    left = right = 0
    sizes = (33, 35, 65, 67, 129, 131, 257, 259)
    for k in sizes:
        mirror = Mirror(k)
        bits, field, _ = descend(mirror)
        audit_stability(mirror, bits, field)
        a, b = force_check(mirror, bits, field, True)
        left += a
        right += b
    require(left and right, "both sides covered")
    print(f"PASS: {len(sizes)} stable examples at lambda=-1/8, "
          f"{left} left moves and {right} right moves.")


if __name__ == "__main__":
    algebra()
    comparison()
    forces()
