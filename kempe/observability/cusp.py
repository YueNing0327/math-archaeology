"""Exact checks of the two-parameter cusp pencil in cusp.md (Python 3.11+)."""
from fractions import Fraction as F
from math import comb

if __package__:
    from .tree import inertia
else:
    from tree import inertia


def parameters(p):
    if type(p) is not int or p < 2:
        raise ValueError("Use an integer p >= 2")
    gap = p*p + p % 2
    return p+1, gap, p+1+gap//2


def pencil(p, x, y):
    """Assemble the affine symmetric blocks entry by entry, without inverses."""
    parameters(p)
    x, y = F(x), F(y)
    z = y if p % 2 else x
    matrix = [[F(0)]*(4*p) for _ in range(4*p)]
    for start, sign, c in ((0, 1, 1), (2*p, -1, 4)):
        last = start + 2*p - 1
        for offset, m, coef, u, v in ((start, p, -sign, x, c*z),
                                     (start+p, p-1, sign, y, 0)):
            for i in range(m):
                j = m-1-i
                matrix[offset+i][offset+j] += coef
                if j+1 < m:
                    matrix[offset+i][offset+j+1] -= coef*u
            matrix[offset][offset] += coef*v
            matrix[last][offset] = matrix[offset][last] = sign*u
    assert matrix == list(map(list, zip(*matrix)))
    return matrix


def winning_point(p, t):
    q, gap, _ = parameters(p)
    t = F(t)
    correction = 2*t**(gap//2)
    return t**p*(1+correction), t**q*(1+F(q, p)*correction)


def binomial_power(shift, step, coef, exponent):
    """Sparse expansion of (t^shift*(1+coef*t^step))^exponent."""
    return {shift*exponent + step*j: comb(exponent, j)*coef**j
            for j in range(exponent+1)}


def combine(terms):
    result = {}
    for power, coefficient in terms:
        result[power] = result.get(power, 0) + coefficient
    return {j: a for j, a in result.items() if a}


def verify_orders(p):
    q, gap, degree = parameters(p)
    step = gap//2
    x = binomial_power(p, step, F(2), 1)
    y = binomial_power(q, step, F(2*q, p), 1)
    assert (max(x), max(y)) == (degree-1, degree)
    xq = binomial_power(p, step, F(2), q)
    yp = binomial_power(q, step, F(2*q, p), p)
    residual = combine(list(xq.items()) + [(j, -a) for j, a in yp.items()])
    cross = combine((i+j-1, a*b*(q*i-p*j))
                    for i, a in x.items() for j, b in y.items())
    assert min(residual) == p*q+gap
    assert 1 < residual[min(residual)] == F(2*q, p) < 4
    assert min(cross) == gap+p+q-1 == 2*degree-2
    assert max(cross) <= max(x)+max(y)-1


def verify_inertia(p):
    q, _, _ = parameters(p)
    down = (2*p, 0, 2*p)
    up = (2*p-1, 0, 2*p+1)
    samples = [(0, 0, (2*p-1, 2, 2*p-1))]
    for t in (F(1, 4), F(-1, 4)):
        x, y = winning_point(p, t)
        samples += [(x, y, up), (t**p, t**q, down), (t**p, 0, down), (0, t**q, down)]
    for x, y, expected in samples:
        assert max(abs(x), abs(y)) < F(1, 4)
        z = y if p % 2 else x
        residual, width = x**q-y**p, x**(p-1)*z*y**p
        assert (width < residual < 4*width) == (expected == up)
        assert inertia(pencil(p, x, y)) == expected
    return len(samples)


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for p in range(2, 101):
        verify_orders(p)
    print("Sparse order and leading coefficient checks: p=2..100.")
    cases = sum(verify_inertia(p) for p in range(2, 9))
    print("Direct rational inertia checks:", cases)
    for p in (2, 3, 6, 10, 100):
        print(f"p={p}: matrix {4*p}, eigenvalue index {2*p}, minimum degree {parameters(p)[2]}")


if __name__ == "__main__":
    verify()
