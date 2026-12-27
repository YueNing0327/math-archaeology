"""Exact checks of the 2r+2 dimensional affine pencil and its degree 2**r arc.

Run python -B kempe/observability/second.py from the repository root.
Only rational arithmetic; no numerical threshold for the sign of an eigenvalue.
"""
from fractions import Fraction as F

if __package__:
    from .tree import inertia
else:
    from tree import inertia


def pencil(u, v):
    """Order: negative pivot, r positive pivots, r constraint nodes, final node.
    Input order: u_0,...,u_r and v_2,...,v_r.
    """
    u, v = list(map(F, u)), list(map(F, v))
    r = len(u) - 1
    if r < 1 or len(v) != r - 1:
        raise ValueError("Expected r+1 entries u and r-1 entries v, r>=1.")
    size = 2*r+2
    matrix = [[F(0)]*size for _ in range(size)]
    matrix[0][0] = -1
    matrix[-1][-1] = -u[r]
    matrix[0][-1] = matrix[-1][0] = u[0]
    diagonal = F(1)
    for i in range(1, r+1):
        matrix[i][i] = diagonal
        matrix[r+i][r+i] = u[i]
        entry = u[i-1] if i < r else u[i-1]/2
        matrix[i][r+i] = matrix[r+i][i] = entry
        if i >= 2:
            matrix[i][-1] = matrix[-1][i] = u[i-2]
            matrix[r+i][-1] = matrix[-1][r+i] = v[i-2]
        diagonal += u[i]
    return matrix


def quotient_product(a, b, d):
    """Coefficients of a*b/d, truncated to the common length; d(0)=1."""
    assert len(a) == len(b) == len(d) and d[0] == 1
    out = []
    for k in range(len(d)):
        coeff = sum(a[i]*b[k-i] for i in range(k+1))
        out.append(coeff - sum(d[i]*out[k-i] for i in range(1, k+1)))
    return out


def arc(r):
    """Return lists of polynomials in ascending power order, through degree 2**r."""
    if type(r) is not int or r < 1:
        raise ValueError("Expected a positive integer r.")
    degree = 2**r
    u = [[0, 1] + [0]*(degree-1)]
    v = []
    d = [1]+[0]*degree
    for i in range(1, r):
        g = quotient_product(u[-1], u[-1], d)
        if i == r-1:
            new = [2*c for c in g]
        else:
            new = g
            new[degree] += 1
        u.append(new)
        d = [a+b for a, b in zip(d, new, strict=True)]
        cross = quotient_product(u[-1], u[-2], d)
        v.append([F(c, 2) for c in cross] if i == r-1 else cross)
    u.append([0]*degree+[F(3, 2) if r >= 2 else F(5, 8)])
    return u, v


def evaluate(polynomials, t, truncate=False):
    def value(coefficients):
        result = F(0)
        for c in reversed(coefficients[:-1] if truncate else coefficients):
            result = result*t + c
        return result
    return list(map(value, polynomials))


def shifted_inertia(matrix, shift):
    return inertia([[entry - (shift if i == j else 0) for j, entry in enumerate(row)]
                    for i, row in enumerate(matrix)])


def check():
    if not __debug__:
        raise RuntimeError("Do not use -O; this self-test uses assertions.")
    u2, v2 = arc(2)
    assert u2 == [[0, 1, 0, 0, 0], [0, 0, 2, 0, 0], [0, 0, 0, 0, F(3, 2)]]
    assert v2 == [[0, 0, 0, 1, 0]]
    for t in (F(1, 5), F(-1, 5), F(1, 4), F(-1, 4)):
        count = inertia(pencil(evaluate(u2, t), evaluate(v2, t)))
        assert count == ((1, 0, 5) if 18*t*t < 1 else (2, 0, 4))
    print("r=2: both sides of the exact threshold 18 t^2 = 1 checked.")
    for r in range(1, 8):
        u, v = arc(r)
        degree, size = 2**r, 2*r+2
        assert inertia(pencil([0]*(r+1), [0]*(r-1))) == (1, r+1, r)
        assert all(next(i for i, c in enumerate(p) if c) == 2**j
                   for j, p in enumerate(u))
        exponent = max(10, degree//4+2)
        if r == 6:
            # The guarantee is local, not on a common radius for all r.
            t = F(1, 1024)
            assert inertia(pencil(evaluate(u, t), evaluate(v, t)))[0] >= 2
        for t in (F(1, 2**exponent), F(-1, 2**exponent)):
            matrix = pencil(evaluate(u, t), evaluate(v, t))
            assert inertia(matrix) == (1, 0, size-1)
            shorter = pencil(evaluate(u, t, True), evaluate(v, t, True))
            assert inertia(shorter)[0] >= 2
            # Enclose lambda_2 / |t|^degree at these sample parameters.
            target = F(1, 2) if r >= 2 else F(3, 8)
            low, high = target-F(1, 100), target+F(1, 100)
            assert shifted_inertia(matrix, low*t**degree)[0:2] == (1, 0)
            assert shifted_inertia(matrix, high*t**degree)[0] >= 2
            # Check the affine scaling identity at the same parameters.
            doubled = pencil([2*x for x in evaluate(u, t)], [2*x for x in evaluate(v, t)])
            zero = pencil([0]*(r+1), [0]*(r-1))
            assert all(doubled[i][j]+zero[i][j] == 2*matrix[i][j]
                       for i in range(size) for j in range(size))
        print(f"n={size:2}, degree={degree:3}, t=+/-2^-{exponent}: gain in ({low}, {high}) "
              "after division by |t|^degree; shorter truncation loses.")


if __name__ == "__main__":
    check()
