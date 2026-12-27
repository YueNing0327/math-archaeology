"""Exact relay.md checks. Closed-form terminal r=1, not the generic existence proof."""
from fractions import Fraction as F

if __package__:
    from .tree import inertia
else:
    from tree import inertia


def zero_matrix(n):
    return [[F(0)] * n for _ in range(n)]


def line(h, u, v):
    matrix = zero_matrix(h)
    for i in range(h):
        matrix[i][i] = 1 + v if i < h-1 else F(1)
        if i:
            matrix[i-1][i] = matrix[i][i-1] = u
    return matrix


def link(h, u, v, s):
    D = line(h, u, v)
    P = [row[:] for row in D]
    P[-1][-1] -= F(1, 2)
    B = [u] + [F(0)] * (h-2) + [(-1)**h * s]
    return D, P, B


def pencil(h, coordinates):
    """Second-smallest-root pencil, coordinates [(u_1,v_1),...,(u_L,v_L)]."""
    if type(h) is not int or h < 2 or len(coordinates) < 2:
        raise ValueError("Need h>=2, L>=2")
    uv = [(F(u), F(v)) for u, v in coordinates]
    u, v = uv[0]
    blocks = [[[-1, u], [u, -v]]]
    for i, ((u, v), (s, t)) in enumerate(zip(uv, uv[1:]), 1):
        _, P, B = link(h, u, v, s)
        if i == len(uv)-1:
            blocks.append([[t, s], [s, 2+2*t]])
            P = [[2*x for x in row] for row in P]
            last = -2*t + v/2
        else:
            last = v - 2*t
        blocks.append([row+[b] for row, b in zip(P, B)] + [B+[last]])
    matrix = zero_matrix(4 + (len(uv)-1)*(h+1))
    start = 0
    for block in blocks:
        for i, row in enumerate(block):
            matrix[start+i][start:start+len(row)] = row
        start += len(block)
    assert start == len(matrix)
    return matrix


def determinant_solve(matrix, right):
    """Ordinary rational elimination; inputs here are positive definite."""
    n = len(matrix)
    a = [row+[b] for row, b in zip(matrix, right, strict=True)]
    determinant = F(1)
    for i in range(n):
        pivot = a[i][i]
        assert pivot > 0
        determinant *= pivot
        a[i] = [v/pivot for v in a[i]]
        for j in range(n):
            if j != i:
                a[j] = [u-a[j][i]*v for u, v in zip(a[j], a[i])]
    return determinant, [row[-1] for row in a]


def test_identity(h, u, v, s):
    D, P, B = link(h, u, v, s)
    det, first = determinant_solve(D, [F(1)]+[F(0)]*(h-1))
    _, last = determinant_solve(P, [F(0)]*(h-1)+[F(1)])
    _, x = determinant_solve(P, B)
    lhs = sum(a*b for a, b in zip(B, x)) + 2*s*s - v
    rhs = u*u*first[0] - v + (2+last[-1]) * (s-u**h/(2*det))**2
    assert lhs == rhs
    if v == u*u:
        assert det == first[0] == 1
    else:
        assert (first[0]-1)/(u*u-v) >= 0


def arc(h, layers, t):
    powers = [F(t)]
    for _ in range(1, layers):
        powers.append(powers[-1]**h/2)
    delta = powers[-1]**4/8
    return [(u, u*u-delta) for u in powers[:-1]] + [(powers[-1], powers[-1]**2/2-delta)]


def check():
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    count = 0
    for h in range(2, 10):
        for u in (F(1, 7), F(-1, 6)):
            for v in (F(-1, 11), u*u, F(2, 9)):
                for s in (F(-1, 8), F(1, 4), u**h/2):
                    test_identity(h, u, v, s)
                    count += 1
    print("Exact completion-of-square identities:", count)
    for h, layers in ((2, 2), (3, 2), (4, 2), (2, 3), (3, 3), (2, 4), (4, 3)):
        n = 4 + (h+1)*(layers-1)
        zero = pencil(h, [(0, 0)]*layers)
        assert inertia(zero) == (1, layers+1, n-layers-2)
        for t in (F(1, 8), F(-1, 8)):
            uv = arc(h, layers, t)
            matrix = pencil(h, uv)
            assert inertia(matrix) == (1, 0, n-1)
            doubled = pencil(h, [(2*u, 2*v) for u, v in uv])
            assert all(a+c == 2*b for ra, rb, rc in zip(zero, matrix, doubled)
                       for a, b, c in zip(ra, rb, rc))
            # Setting the first deficit to zero kills strict improvement.
            u = uv[0][0]
            assert inertia(pencil(h, [(u, u*u)]+uv[1:])) == (1, 1, n-2)
        print(f"h={h}, L={layers}, n={n}: both signs pass, explicit degree {4*h**(layers-1)}")


if __name__ == "__main__":
    check()
