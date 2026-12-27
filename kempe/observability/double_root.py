"""Five by five integer pencil: exact checks for double-root.md.

Run python -B kempe/observability/double_root.py from the repository root.
Polynomial coefficients are in ascending order. No floating point tests.
"""
from fractions import Fraction as F
from itertools import product as tuples

if __package__:
    from .power import product as mul, subtract as sub, evaluate
    from .tree import inertia
else:
    from power import product as mul, subtract as sub, evaluate
    from tree import inertia


ONE = [1]
RADIUS = F(1, 32)
ARC = ([0, 1, 0, 0, 0, -F(1, 4), 0, -1],   # x
       [0, 0, 1, 0, 0, 0, -F(1, 2)],         # p = y-z
       [0, 0, 0, 0, 1])                       # z


def add(*args):
    out = [0]
    for poly in args:
        out = sub(out, [-v for v in poly])
    return out


def square(poly):
    return mul(poly, poly)


def coefficient(poly, j):
    return poly[j] if j < len(poly) else 0


def first(poly):
    return next((i, v) for i, v in enumerate(poly) if v)


def pencil(x, p, z):
    y = p+z
    a = 1+p-z
    return [[y-1, 0, 0, x, 0],
            [0, a, x, 0, x],
            [0, x, a, y, 0],
            [x, 0, y, -p, -z],
            [0, x, 0, -z, p]]


def numerators(s, p, z):
    """Return 1-y, R and numerators (1-y) R S11, R S12, R S22."""
    y = add(p, z)
    a = sub(add(ONE, p), z)
    h, r = sub(ONE, y), sub(square(a), s)
    n11 = sub(mul(s, r), mul(h, add(mul(p, r), mul(square(y), a))))
    n12 = sub(mul(y, s), mul(z, r))
    n22 = sub(mul(p, r), mul(a, s))
    return h, r, n11, n12, n22


def check_schur():
    values = [F(j, 16) for j in (-2, -1, 0, 1, 2)]
    for x, p, z in tuples(values, repeat=3):
        h, r, aa, bb, cc = (v[0] for v in numerators([x*x], [p], [z]))
        assert h > 0 and r > 0
        neg, zero, pos = inertia([[aa/(h*r), bb/r], [bb/r, cc/r]])
        assert inertia(pencil(x, p, z)) == (1+neg, zero, 2+pos)
    assert inertia(pencil(0, 0, 0)) == (1, 2, 2)
    print("125 Schur comparisons, including inertia (1,2,2) at the origin.")


def check_jets():
    p, z = [0, 1, 0, 0, 2], [0, 0, 1, 0, 1]
    for j, row in enumerate([(1, 0, -1), (0, 1, 0), (0, 0, 0),
                             (2, 1, -2), (0, 4, 4)], 1):
        polys = numerators([0, 1], p[:j], z[:j])[2:]
        assert all(all(v == 0 for v in poly[:j]) for poly in polys)
        assert tuple(coefficient(poly, j) for poly in polys) == row
    _, _, aa, bb, cc = numerators([0, 1], p, z)
    assert aa[:6] == [0]*6
    assert first(bb) == (5, 4) and first(cc) == (5, 4)
    _, _, aa, bb, cc = numerators([0, 1], [0, 1, 0, 0, 2, -2], [0, 0, 1, 0, 1, 4])
    assert first(aa) == first(cc) == (5, 2)
    assert bb[:6] == [0]*6
    print("Order-five coefficients in s: baseline (0,4,4), centered (2,0,2).")


def check_elimination():
    # Interpolate in A,B after the explicit substitutions. All expressions
    # checked on this grid have separate degrees at most 7 and 4.
    for a, b in tuples(range(8), range(5)):
        u = a*a
        c = -3*a*b-a**3
        e = -F(12*a*c+6*b*b+12*u*b+u*u+1, 4)
        f = -a*e-b*c
        x = [0, 1, a, b, c, e, f]
        s = square(x)
        p = add(s, mul([2], square(square(s))))
        z = add(square(s), square(square(s)))
        assert coefficient(z, 7) == coefficient(p, 7) == coefficient(z, 8) == 0
        q = -24*b*b+8*u*b+10*u*u+6
        l, m = 24+93*u+91*u**3, 119*u*u-15
        assert coefficient(z, 9) == a*q
        assert 12*coefficient(p, 8) == l+m*b+F(3*b-29*u, 2)*q
        if not a:
            assert 2*coefficient(p, 8) == 4-b*(6*b*b+1)
            assert coefficient(p, 10) == e*e+16*b
    # Univariate polynomial certificate after eliminating b, no divisions.
    l, m = [24, 93, 0, 91], [-15, 0, 119]
    result = sub(add(mul([24], square(l)), mul([0, 8], mul(l, m))),
                 mul([6, 0, 10], square(m)))
    assert result == mul([6], [2079, 17376, 35931, 21280, 72429, 0, 23961])
    print("Degree-six obstruction: coefficient identities and positive polynomial.")


def positive(poly, order, lead):
    assert first(poly) == (order, lead) and order % 2 == 0
    tail = sum(abs(v)*RADIUS**(i-order) for i, v in enumerate(poly) if i > order)
    assert tail < lead
    return 1 + (10**6*tail)//lead


def check_arc():
    x, p, z = ARC
    h, r, aa, bb, cc = numerators(square(x), p, z)
    det = sub(mul(aa, cc), mul(h, square(bb)))
    assert bb[:12] == [0]*12
    ratios = [positive(poly, order, lead) for poly, order, lead in
              [(h, 0, 1), (r, 0, 1), (aa, 10, F(1, 16)),
               (cc, 10, F(63, 16)), (det, 20, F(63, 256))]]
    print(f"0 < |t| <= {RADIUS}: maximum tail/lead < {max(ratios)}/1000000.")
    for sign, exponent in tuples((-1, 1), (5, 7, 10, 16)):
        t = F(sign, 2**exponent)
        original = pencil(*(evaluate(v, t) for v in ARC))
        shorter = pencil(*(evaluate(v[:7], t) for v in ARC))
        assert inertia(original) == (1, 0, 4)
        assert inertia(shorter)[0] >= 2
        if exponent == 5:
            print(f"t={t}: degree seven {inertia(original)}; cut {inertia(shorter)}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O; assertions are part of the checks.")
    check_schur()
    check_jets()
    check_elimination()
    check_arc()
