"""Free priors on the unit cycle: shoot in floats, certify in rationals.

    python -B free_search.py
    python -B free_search.py 57 9 1.075 2.491

The second command tries one reflection-symmetric shooting seed. A failed
shot, or a certified ratio below one, never proves a forest is optimal.
"""
import argparse
from fractions import Fraction as F
from math import copysign

if __package__:
    from . import cycles
else:
    import cycles


def orbit(n, radius, transverse):
    """Floating proposal only. Include two extra points to check return."""
    p = [complex(radius), complex(radius - .5, transverse)]
    for _ in range(n):
        p.append(2*p[-1] - p[-2] - p[-1]/abs(p[-1]))
    return p


def residual(n, radius, transverse):
    """Half-cycle mismatch and its two real partial derivatives (complex)."""
    a, ax, ay = complex(radius), 1, 0
    z, zx, zy = complex(radius - .5, transverse), 1, 1j
    for _ in range(1, (n+1)//2):
        length = abs(z)
        unit = z/length

        def derivative(v):
            return 1j*unit*(unit.conjugate()*v).imag/length

        new = 2*z - a - unit
        dx = 2*zx - ax - derivative(zx)
        dy = 2*zy - ay - derivative(zy)
        a, ax, ay, z, zx, zy = z, zx, zy, new, dx, dy
    if n % 2:
        return z-a.conjugate(), zx-ax.conjugate(), zy-ay.conjugate()
    return z-a.real-copysign(.5, z.real), zx-ax.real, zy-ay.real


def shoot(n, radius, transverse):
    """Try Newton's method, without claiming completeness or exact closure."""
    for _ in range(25):
        error, dx, dy = residual(n, radius, transverse)
        if abs(error) < 1e-10:
            if radius > 0 and transverse > 0:
                return radius, transverse
            break
        jacobian = (dx.conjugate()*dy).imag
        if not jacobian:
            break
        radius -= (error.conjugate()*dy).imag/jacobian
        transverse -= (dx.conjugate()*error).imag/jacobian
    raise ValueError("No positive shot found from this seed")


def det(u, v):
    return u[0]*v[1] - u[1]*v[0]


def complete(interior):
    """Complete weights 1,...,n-3 to an exact double eigenvalue at 1."""
    p = [(F(1), F(0)), (F(0), F(1))]
    interior = tuple(map(F, interior))
    for value in interior:
        if value <= 0:
            raise ValueError("Interior weights must be positive")
        u, v = p[-2:]
        coefficient = 2 - 1/value
        p.append((coefficient*v[0]-u[0], coefficient*v[1]-u[1]))
    x, y = p[-1]
    if not y:
        raise ValueError("Singular chart: try a cyclic shift")
    p.append((-(1+x)/y, F(-1)))
    n = len(p)
    assert all(det(p[i-1], p[i]) == 1 for i in range(n))
    coefficients = [det(p[i-1], p[(i+1) % n]) for i in range(n)]
    if max(coefficients) >= 2:
        raise ValueError("No finite positive completion in this chart")
    weights = [1/(2-c) for c in coefficients]
    assert tuple(weights[1:-2]) == interior
    return p, weights


def certify(interior, b):
    """Cross-check winding by signs, then inertia independently. Exact ratio."""
    p, weights = complete(interior)
    n = len(p)
    for slope in range(1, n+2):
        projection = [x+slope*y for x, y in p]
        if all(projection):
            break
    assert all(projection)
    changes = sum(v*projection[i-1] < 0 for i, v in enumerate(projection))
    if changes != b+1:
        raise ValueError(f"Wrong winding for b={b}: {changes} sign changes")
    assert cycles.cycle_inertia(weights, 1) == (b, 2, n-b-2)
    return 1/(sum(weights)*cycles.forest_value(n, b))


def candidate(n, b, radius, transverse, scale=1000):
    """Round n-3 suggested weights. Only the final rational table is tested."""
    p = orbit(n, radius, transverse)
    mismatch = max(abs(p[i]-p[n+i]) for i in (0, 1))
    interior = [F(round(scale*abs(z)), scale) for z in p[1:n-2]]
    ratio = certify(interior, b)
    floor = ratio * 10**6 // 1
    print(f"{n=}, {b=}: floating mismatch ~{mismatch:.2g}; "
          f"exact inertia ({b}, 2, {n-b-2}), "
          f"{floor}/10^6 <= ratio < {floor+1}/10^6")
    return ratio


def fixed_bound():
    """57 stations: planar witness valid for every balanced cyclic order."""
    short = (F(5, 2), F(0))
    long = (F(5999, 2000), F(1, 50))
    center = -F(1, 125)
    assert 2*long[1] + 5*center == 0
    assert (long[0]-2)**2 + (long[1]-center)**2 < 1
    ss, sl, ll = F(402, 1000), F(323, 1000), F(340, 1000)
    for (a, y), (c, z), x, bound in ((short, short, ss, 997),
                                     (short, long, sl, 994),
                                     (long, long, ll, 952)):
        base = a*a+y*y+c*c+z*z
        u, v = a*c-y*z, a*z+c*y
        assert u > 0 and v >= 0 and base-2*u < 1
        cos_lower = 1-x*x/2+x**4/24-x**6/720
        sin_lower = x-x**3/6+x**5/120-x**7/5040
        assert base - 2*(u*cos_lower + v*sin_lower) < F(bound, 1000)
    for runs in (1, 2, 3):
        total = (6-runs)*ss+2*runs*sl+(3-runs)*ll
        assert total >= F(3144, 1000) > F(22, 7) > cycles.pi_bound(7)
    # Conversely, for (7,6,6) repeated three times the unbent angles
    # sum to LESS than pi. This is not a no-improvement example.
    for x, cosine in ((F(403, 1000), F(23, 25)), (F(318, 1000), F(19, 20))):
        assert 1-x*x/2+x**4/24 < cosine
    assert F(3*403+6*318, 1000) < cycles.pi_bound(6)
    energy = 105 + 3*(10+2*(long[0]**2+long[1]**2)+5*center**2)
    assert 189/energy == F(42000000, 41996747) < F(1000078, 10**6)
    return 189/energy


def check():
    assert cycles.sturm_compare(57, 9) == -1
    assert cycles.forest_value(57, 9) == F(1, 189)
    half = (3, 8, 12, 14, 13, 9, 4, 7, 12, 15)
    raw = (half + half[:0:-1])*3
    assert sum(raw) == 573
    ratio = F(501, 500)
    assert cycles.cycle_inertia(raw, sum(raw)*ratio/189) == (9, 0, 48)
    upper = fixed_bound()
    assert upper < ratio
    print(f"57,9: equal < forest; balanced sums <= {upper} x forest; "
          f"integer free design > {ratio} x forest")
    seeds = (
        (34, 7, 2.391785848930934, .86605412474271, 999281),
        (56, 9, .9662554864789332, 2.449312194156457, 997874),
        (57, 9, 1.074989616385102, 2.491102628913273, 1002683),
        (81, 11, .803017682727104, 3.001747679053964, 998352),
    )
    for n, b, radius, transverse, expected in seeds:
        value = candidate(n, b, radius, transverse)
        assert expected < 10**6*value < expected+1
    r, t = shoot(57, 1.075, 2.491)
    assert tuple(round(3*abs(z)) for z in orbit(57, r, t)[:57]) == raw


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?")
    parser.add_argument("b", type=int, nargs="?")
    parser.add_argument("radius", type=float, nargs="?")
    parser.add_argument("transverse", type=float, nargs="?")
    parser.add_argument("--scale", type=int, default=1000)
    args = parser.parse_args()
    if args.n is None:
        check()
    elif (None in (args.b, args.radius, args.transverse) or
          not 3 <= args.b <= args.n-2 or args.b % 2 == 0 or args.scale < 1):
        parser.error("Need n b radius transverse, odd 3 <= b <= n-2, scale >= 1")
    else:
        try:
            seed = shoot(args.n, args.radius, args.transverse)
            print("floating seed:", seed)
            candidate(args.n, args.b, *seed, args.scale)
        except (ValueError, ArithmeticError) as exc:
            parser.error(str(exc))
