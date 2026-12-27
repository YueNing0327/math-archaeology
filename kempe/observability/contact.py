"""Exact checks for contact.md. No floating-point trigonometry.

Run: python -B kempe/observability/contact.py
"""
from fractions import Fraction as F
if __package__:
    from .balance import ZERO, ONE, add, mul, jet, trace, times
else:
    from balance import ZERO, ONE, add, mul, jet, trace, times


def check_boundary(side):
    """Use the original two-block recursion, with no strict offset (S=0)."""
    v1, v2 = jet(side)
    degree = 2**(side*side+1)
    assert len(v1) == len(v2) == degree+1
    # x=2t, Y1=2V1, Y2=2V2, z/2=V1[a-1,2a-1].
    zhalf = [m[side-1][2*side-1] for m in v1]
    assert zhalf[:degree//2] == [ZERO]*(degree//2)
    assert zhalf[degree//2] == ONE
    for i in range(degree+1):
        w = ZERO
        for j in range(1,i):
            w = add(w, mul(zhalf[j], zhalf[i-j]))
        value = add(add(trace(v1[i]), trace(v2[i])), w)
        assert value == times(4*(i == 2)-3*(i == degree), ONE)
    print(f"a={side}: exact g(2t) through order {degree}: 4t^2 - 3t^{degree}")


def check_small(t):
    """Verify that the intermediate-value and cost bounds apply at t."""
    assert 0 < abs(t) <= F(1, 8)
    scale = 1-t*t/2
    x2, cost = 8*t*t/scale**2, 8*t*t/scale
    assert x2 < F(1, 7) and cost < 1
    assert x2-cost == 4*t**4/scale**2
    assert 0 < 2*t*t+(1-t*t)**2-1 == t**4
    lower = x2/(2*(1+x2))
    assert 0 < lower < x2/2 < 1
    assert lower*(1+x2-lower**2) < x2/2
    assert x2-3*lower**2/4 < cost


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O; assertions are the verification.")
    for a in (1, 2):
        check_boundary(a)
    for k in range(1, 65):
        for direction in (-1, 1):
            check_small(F(direction*k, 512))
    print("128 rational checks on the q=2 arc (including both endpoints).")
