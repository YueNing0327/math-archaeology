"""Exact checks of the extremal affine families from capacity.md, section 4."""
from fractions import Fraction as F

if __package__:
    from .tree import inertia
else:
    from tree import inertia


def build_matrix(m, p, yy, hh):
    n = m+p+1
    out = [[F(0)]*n for _ in range(n)]
    t, h = yy[0][0], hh[0][0]
    for i, row in enumerate(yy):
        out[i][i] = 1+h
        for j, val in enumerate(row):
            out[i][p+1+j] = out[p+1+j][i] = val
    out[p][p] = -1+h
    if m == 1:
        out[0][0] += yy[1][0]
        out[0][1] = out[1][0] = t
        out[p][-1] = out[-1][p] = t
    else:
        out[p][p+2] = out[p+2][p] = t
    for i, row in enumerate(hh):
        out[p+1+i][p+1:] = row
    return out


def arc(m, p, t, degree):
    yy = [[F(0)]*m for _ in range(p)]
    hh = [[F(0)]*m for _ in range(m)]
    yy[0][0] = t
    if degree >= 2:
        if m == 1:
            yy[1][0] = t*t
        else:
            hh[0][0], hh[1][1] = t*t, -t*t
            if degree == 4:
                for i in range(m):
                    hh[i][i] += t**4*(F(2, m) - int(i < 2))
    return yy, hh


def verify():
    count = 0
    for p in range(1, 6):
        for m in range(1, 11):
            if m == p == 1:
                continue
            minimum = 2 if m <= 2 else 4
            n = p+m+1
            origin = build_matrix(m, p, *arc(m, p, F(0), minimum))
            assert inertia(origin) == (1, m, p)
            for sign in (-1, 1):
                for exp in (3, 5, 9):
                    t = F(sign, 2**exp)
                    good = build_matrix(m, p, *arc(m, p, t, minimum))
                    cut = build_matrix(m, p, *arc(m, p, t, minimum-1))
                    assert inertia(good) == (1, 0, n-1)
                    # With m >= 3 the degree-2 truncation ties: coordinates
                    # 3,...,m in the Schur block are identically zero.
                    if m >= 3:
                        assert inertia(cut) == (1, m-2, p+2)
                    else:
                        assert inertia(cut)[0] >= 2
                    if m == 1:
                        assert t*t - (t*t-2*t*t**3+(1+t*t)*t**4) == t**4-t**6
                    count += 1
    print(f"PASS: {count} exact tests of the full-capacity arcs and their truncations.")


if __name__ == "__main__":
    verify()
