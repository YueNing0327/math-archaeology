"""Exact checks for simple-root.md. Python standard library only."""
from fractions import Fraction as F
from random import Random


def matrix(x, z):
    """Homogenize (4) in order t, u, v1,...,vr, w."""
    n = len(x)+3
    out = [[F(0)]*n for _ in range(n)]

    def put(i, j, val):
        out[i][j] = out[j][i] = F(val)

    put(0, 0, -1)
    put(0, 1, x[0])
    if len(x) >= 2:
        put(0, 2, x[1])
    for i, xi in enumerate(x):
        put(i+2, 1, -xi)
        put(i+2, i+2, 1+2*(x[i+1] if i+1 < len(x) else z))
        if i+1 < len(x):
            put(i+2, i+3, -xi)
    put(-1, -2, x[-1])
    put(-1, -1, 1)
    put(-1, 1, -z)
    return out


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def check_form(r, rng):
    def number():
        return F(rng.randint(-20, 20), rng.randint(1, 10))

    x, v = [[number() for _ in range(r)] for _ in range(2)]
    z, t, w = number(), number(), number()
    g, lifted = v[:], v[:]
    g[0] -= t
    lifted[0] += t
    for i in range(r-1):
        g[i] += v[i]*lifted[i+1]
        g[i+1] -= v[i]*lifted[i]
    assert dot(lifted, g) == dot(v, v)-t*t
    value = (dot(v, v)+w*w-t*t-2*dot(x, g)
             +2*x[-1]*w*v[-1]-2*z*w+2*z*v[-1]**2)
    vector = [t, 1, *v, w]
    assert dot(vector, [dot(row, vector) for row in matrix(x, z)]) == value


def branch(r):
    """V = t e1 + K(V)(V + t e1), truncated through degree D."""
    degree = 1 << r
    v = [[0]*(degree+1) for _ in range(r)]
    v[0][1] = 1
    for n in range(2, degree+1):
        for i in range(r-1):
            for j in range(1, n):
                v[i][n] -= v[i][j]*v[i+1][n-j]
                v[i+1][n] += v[i][j]*(v[i][n-j]+int(i == 0 and n-j == 1))
    for i, row in enumerate(v):
        first = 1 << i
        assert not any(row[:first])
        assert row[first] == (1 if not i else 2**(first//2))
    # Check norm preservation mod t^(D+1), not using the recurrence.
    for n in range(2, degree+1):
        assert sum(dot(row[1:n], row[n-1:0:-1]) for row in v) == int(n == 2)
    return v


def evaluate(v, t, best=False, omit_last=False):
    """Evaluate through D or D-1. z has only its leading monomial."""
    degree = len(v[0])-1
    x = []
    for row in v:
        value = F(0)
        for coeff in reversed(row[:degree+1-int(omit_last)]):
            value = value*t+coeff
        x.append(value/2)
    x[0] += t/2
    kappa = F(1) if len(x) == 1 else F(1, 2)
    z = (kappa+int(best))*v[-1][degree//2]**2*t**degree
    return x, F(0) if omit_last else z


def inertia_at(mat, level=F(0)):
    """Exact signed pivots: positive group first, t next, u last.

    Fraction-free elimination; only called where all but the final pivot
    are known to be nonzero. The diagonal entries before each update are
    the leading principal determinants of the permuted scaled matrix.
    """
    order = [*range(2, len(mat)), 0, 1]
    scale = max([level.denominator]+[v.denominator for row in mat for v in row])
    assert scale & (scale-1) == 0  # All sampled quantities are dyadic.
    scaled = [[(mat[i][j]-level*int(i == j))*scale for j in order] for i in order]
    assert all(v.denominator == 1 for row in scaled for v in row)
    a = [[int(v) for v in row] for row in scaled]
    previous, neg, pos = 1, 0, 0
    for k in range(len(a)):
        current = a[k][k]
        neg += int(current*previous < 0)
        pos += int(current*previous > 0)
        if k+1 < len(a):
            assert current
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                val, rem = divmod(current*a[i][j]-a[i][k]*a[k][j], previous)
                assert not rem
                a[i][j] = val
        previous = current
    return neg, len(a)-neg-pos, pos


def check():
    rng = Random(271828)
    for r in range(1, 8):
        degree, size = 1 << r, r+3
        assert inertia_at(matrix([0]*r, 0)) == (1, 1, r+1)
        for _ in range(12):
            check_form(r, rng)
        v = branch(r)
        if r == 5:
            assert inertia_at(matrix(*evaluate(v, F(1, 1024)))) == (2, 0, 6)
        step = F(1, 1 << (degree+10))
        for t in (-step, step):
            x, z = evaluate(v, t)
            if r == 2:
                assert x == [t-t**3, t**2-3*t**4] and z == 2*t**4
            assert inertia_at(matrix(x, z)) == (1, 0, size-1)
            short = matrix(*evaluate(v, t, omit_last=True))
            assert inertia_at(short) == (2, 0, size-2)
            optimal = matrix(*evaluate(v, t, best=True))
            leading = (3 if r == 1 else 2**(degree+1))*t**(2*degree)
            assert inertia_at(optimal, F(63, 64)*leading) == (1, 0, size-1)
            assert inertia_at(optimal, F(65, 64)*leading) == (2, 0, size-2)
        print(f"n={size:2d}, parameters={r+1}, degree={degree:3d}: "
              "both signs, truncation and gain brackets passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    check()
