"""Rational box certificate for one-angle.md.  Run with Python 3.10+."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt


DEN = 1 << 32


@lru_cache(None)
def sqrt_down(x):
    return F(isqrt(x.numerator * DEN**2 // x.denominator), DEN)


@lru_cache(None)
def cbrt_down(x):
    numerator = x.numerator * DEN**3 // x.denominator
    low, high = 0, 1 << ((numerator.bit_length() + 2) // 3)
    while low + 1 < high:
        middle = (low + high) // 2
        if middle**3 <= numerator:
            low = middle
        else:
            high = middle
    return F(low, DEN)


@lru_cache(None)
def omega_up(v):
    return F(9, 10) * (1 - (1 - v)**9 * sqrt_down(1 - v))


def small_projection():
    # t = v^(1/3).  Below 1/4 use Omega(v) <= 171 v / 20.
    assert (F(171, 20) + 3) / 4 < 3 * F(5, 4)
    assert F(5, 4)**3 < 2
    boxes = [(F(1, 4), F(1), 0)]
    count = depth = 0
    while boxes:
        lo, hi, level = boxes.pop()
        if (1 - lo**3) * omega_up(hi**3) <= 3 * lo**2 * (cbrt_down(F(2)) - hi):
            count += 1
            depth = max(depth, level)
            continue
        assert level < 32
        mid = (lo + hi) / 2
        boxes.extend([(lo, mid, level + 1), (mid, hi, level + 1)])
    return count, depth


@lru_cache(None)
def chi_down(L, a):
    return min(a, cbrt_down(a**3 / (L * (1 + a)**2)))


def threshold(L, band):
    return L / 4 if band == 0 else F(3, 8) if band == 1 else F(5, 12)


@lru_cache(None)
def early_subsidy_down(L, band):
    if band == 0:
        root_up = sqrt_down(L) + F(1, DEN)
        return 2 * (1 - root_up / 5) / (2 + root_up)
    root = sqrt_down(threshold(L, band))
    return 2 * (sqrt_down(1 / L) - F(1, 5)) * root / (1 + root)


@lru_cache(None)
def late_subsidy_down(L0, L1, a, band):
    """Lower bound for min_b b + a B, uniform for L0 <= L <= L1."""
    tau = threshold(L1, band)
    x = a * (sqrt_down(1 / L1) - F(1, 5))
    if x**2 <= L0**2 * tau**3:
        return 2 * x * (sqrt_down(1 / tau) - 1)
    if x >= L0:
        return (1 - tau) * L0
    return max(F(0), 3 * cbrt_down(L0 * x**2) - L0 * tau - 2 * x)


def certify(L0, L1, lo, hi, u, w, band):
    # v in [lo,hi], e in [u,w], a = v + e.
    a0, a1 = lo + u, hi + w
    H = omega_up(hi) - chi_down(L1, a0)
    if H <= 0:
        return True
    early = H - early_subsidy_down(L1, band)
    if early > 0 and 1 + w > L0 * (1 - 3 * early / 8):
        return False
    if L1 <= 1:
        # Lower bound for min_{s >= a} Q(s) + sH, using the upper H
        # (the resulting dual expression is increasing in H).
        m = 2 - sqrt_down(1 / L1) - H / 2
        t = max(min(a0, 1), m)
        if (1 + w) * H <= (L0 + t**2 - 2 * m * t
                            + late_subsidy_down(L0, L1, a0, band)):
            return True
    bracket = 1 + w - L0 * (1 - 3 * H / 8)
    if bracket <= 0:
        return True
    if H * bracket <= late_subsidy_down(L0, L1, a0, band):
        return True
    # M(a)/a is nonincreasing; avoid loss of relative precision at a=0.
    return F(171, 20) * a1 * bracket <= late_subsidy_down(L0, L1, a1, band)


def boxes_proof(left, right, band):
    stack = [((left, right, F(0), F(1), F(0), F(11)), 0)]
    count = depth = 0
    while stack:
        box, level = stack.pop()
        if certify(*box, band):
            count += 1
            depth = max(depth, level)
            continue
        assert level < 70, box
        i = max((0, 2, 4), key=lambda i: box[i + 1] - box[i])
        mid = (box[i] + box[i + 1]) / 2
        stack.append((box[:i] + (mid,) + box[i + 1:], level + 1))
        stack.append((box[:i + 1] + (mid,) + box[i + 2:], level + 1))
    return count, depth


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    c, d = F(171, 170), F(2, 85)
    a, b, h = (F(n, 85019) for n in (28573, 28557, 27889))
    assert a + b + h == 1
    assert c*a + d*h == c*b + d*a == c*h + d*(a+b) == F(4997539, 14453230)
    assert 12 * (1 - F(9, 10)**3) > 3
    assert 12 * (1 - F(3, 8) * F(9, 10)) > 3
    assert 12 * F(9, 10)**3 + 2 < 11
    print("small L", small_projection())
    print("1/4 to 1/2", boxes_proof(F(1, 4), F(1, 2), 0))
    print("1/2 to 9/10", boxes_proof(F(1, 2), F(9, 10), 1))
    print("9/10 to 1", boxes_proof(F(9, 10), F(1), 2))
    print("1 to 12", boxes_proof(F(1), F(12), 2))
