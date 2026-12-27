"""Exact checks for degree.md. Matrix sizes grow with the path degree q.
Run: python -B kempe/observability/degree.py
"""
from fractions import Fraction as F

if __package__:
    from .tree import inertia
else:
    from tree import inertia


def pencil(q, x, y):
    """The original two affine blocks; the tridiagonal chain is last."""
    if type(q) is not int or q < 3:
        raise ValueError("q must be an integer at least 3")
    x, y = F(x), F(y)
    matrix = [[F(0)] * (q + 2) for _ in range(q + 2)]
    matrix[0][0], matrix[1][1], matrix[2][2] = -1-y, y, -y
    matrix[0][1] = matrix[1][0] = x
    for j in range(3, q+2):
        matrix[j][j] = F(1)
        matrix[j][j-1] = matrix[j-1][j] = x
    return matrix


def bounds(q, x):
    """Return h_(q-1), h_q, and the exact upper limit for R."""
    x = F(x)
    if not (q >= 3 and abs(x) < F(1, 4)):
        raise ValueError("Need q >= 3 and |x| < 1/4")
    d = [F(1), F(1)]
    h = [F(0), x*x]
    for i in range(2, q+1):
        d.append(d[-1] - x*x*d[-2])
        h.append(x*x/(1-h[-1]))
        assert h[i] == x*x*d[i-1]/d[i]
        assert h[i] - h[i-1] == x**(2*i)/(d[i]*d[i-1])
    upper = x**(2*q) / d[q-1]**2
    assert x*x - h[q-1] + h[q-1]**2 == upper
    return h[-2], h[-1], upper


def check():
    if not __debug__:
        raise RuntimeError("Use Python without -O for verification")
    count = 0
    for q in range(3, 16):
        for x in (F(1, 8), -F(1, 13)):
            h, next_h, upper = bounds(q, x)
            # Independent dense symmetric elimination, not the chain recursion.
            for z, expected in ((h, (1, 1, q)), ((h+next_h)/2, (1, 0, q+1)),
                                (h/2, (2, 0, q)), (2*next_h, (2, 0, q))):
                residual = x*x - z + z*z
                assert (0 < residual < upper) == (expected[0:2] == (1, 0))
                assert inertia(pencil(q, x, -z)) == expected
                count += 1
    print(f"Exact strip, equality and both exterior sides: {count} inertia checks.")
    for t in (F(1, 5), F(-1, 5), F(1, 10), F(1, 10**6)):
        x, y = t-t**3/2, -t*t
        assert x*x+y+y*y == t**6/4
        assert 0 < t**6/4 < bounds(3, x)[-1]
        assert inertia(pencil(3, x, y)) == (1, 0, 4)
        # Same quadratic jet, but no cubic correction to x.
        assert inertia(pencil(3, t, y)) == (2, 0, 3)
    print("q=3: cubic wins and its degree-two truncation loses on all four samples.")


if __name__ == "__main__":
    check()
