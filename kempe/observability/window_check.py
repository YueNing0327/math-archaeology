"""Coefficient tolerance for the five-row example; no floating point arithmetic."""
from fractions import Fraction as F

if __package__:
    from .double_root import ARC, evaluate, inertia, mul, numerators, pencil, square, sub
else:
    from double_root import ARC, evaluate, inertia, mul, numerators, pencil, square, sub


def check_endpoints():
    x, p, z = ARC
    for alpha, slope in ((F(-63, 32), F(17, 4)), (F(1, 32), F(1, 4))):
        for correction in (0, slope):
            xx = x+[0, -alpha, 0, -correction]
            h, r, a, b, d = numerators(square(xx), p, z)
            assert h[0] == r[0] == 1
            assert a[:10] == b[:10] == d[:10] == [0]*10
            assert a[10] == F(1, 16)-2*alpha
            assert b[10] == 0 and d[10] == F(63, 16)+2*alpha
            det = sub(mul(a, d), mul(h, square(b)))
            assert det[:22] == [0]*22
            if correction:
                assert det[22] == 0
            else:
                assert det[22] == (-34 if alpha < 0 else 2)
                print("alpha:", alpha, "coefficient:", det[22], "root slope:", slope)
    h, r, a, b, d = numerators(square(x+[0, F(31, 32)]), p, z)
    assert (a[10], b[10], d[10]) == (2, 0, 2)


def check_steps():
    x, p, z = ARC
    for c in (F(1), F(1023, 1024), F(32769, 32768), F(0)):
        for denominator in (32, 64):
            win = c == 1 or (c != 0 and denominator == 32)
            for sign in (1, -1):
                t = F(sign, denominator)
                values = [evaluate(poly, t) for poly in (x[:-1]+[-c], p, z)]
                counts = inertia(pencil(*values))
                assert counts == ((1, 0, 4) if win else (2, 0, 3))
            print("c:", c, "denominator:", denominator, counts)


if __name__ == "__main__":
    check_endpoints()
    check_steps()
