"""Full-support obstruction for a unit cycle. Arguments: n b, where b=r+1."""
from fractions import Fraction
from itertools import product
from math import factorial
import sys


TURN_PRICE = Fraction(57, 25)


def path_cost(n, b):
    length, long_count = divmod(n, b)
    return Fraction((b-long_count)*(length**3-length)
                    + long_count*((length+1)**3-(length+1)), 12)


def window(alpha, p):
    return (Fraction(p+1, 2)/alpha - Fraction(p*(p+2), 4)
            + alpha*p*(p+1)*(p+2)/24)


def obstruction(n, b):
    if not (3 <= b < n and b % 2 == 1):
        raise ValueError("This test is for odd 3 <= b < n.")
    alpha = TURN_PRICE*(b+1)/n
    p = max(0, 2//alpha - 1)
    lower = n*window(alpha, p)
    cost = path_cost(n, b)
    return p, lower, cost, (n <= 2*b or lower >= cost)


def improved_window(n, b):
    alpha = TURN_PRICE*(b+1)/n
    if alpha > 1:
        return None
    return n*window(alpha, 1)+Fraction("0.032")*Fraction("3.14")*(b+1)/4


def check_remainder():
    """Tangent and endpoint bounds used in the addendum; rational Taylor enclosures."""
    q = Fraction
    def trig(value, sin, upper):
        # Both Taylor polynomials through degree 16. Derivatives bounded by 1.
        total = sum((-1)**(j//2)*value**j/factorial(j) for j in range(int(sin), 17, 2))
        error = value**17/factorial(17)
        return total + (error if upper else -error)
    u = q("1.85")
    assert q("0.693")*q("1.57") > 1 and trig(u, True, False) > q("0.9")
    assert q("0.693")*u-1+trig(u, False, False) > 0
    assert trig(u, False, True) < -q("0.27")
    a, c = q("0.9175"), q("1.329375")
    assert a-c+trig(q(1), False, False) > 0
    assert a*q("1.57")-c > 0
    assert (a-1)*q("2.6")-c+q("1.57") > 0
    assert a*q("2.6")-c-1 > 0
    t = q("2.584")
    assert (q("0.693")*t-1+trig(t,False,False)
            +q("0.34")*trig(t/2,False,False)-q("0.0289")) > q("0.006")
    for upper in (True, False):
        assert abs(q("0.693")-trig(t,True,upper)-q("0.17")*trig(t/2,True,upper)) < q("0.001")
    assert q(5,2)-65*TURN_PRICE*12/(64*11)+q("0.032")*q("3.14")*12/44 > 0
    for n in range(28, 34):
        assert improved_window(n, 11) > path_cost(n, 11)
    print("Addendum: b=11, n=28..33 certified by one-step remainder.")


def check_angle():
    # sin(2.33) from alternating Taylor series; pi < 22/7.
    x = Fraction(233, 100)
    slope = Fraction(29, 40)
    assert sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(6)) > slope
    assert slope*x > 1 and (slope*x-1)**2 > 1-slope**2
    assert slope*Fraction(22, 7) < TURN_PRICE
    assert Fraction(5, 2)-65*TURN_PRICE*14/(13*64) == Fraction(1, 160)


def check_window():
    # Exhaust all closed eight-step walks with unit horizontal/vertical edges.
    # Every angle is 0, pi/2 or pi; the turn total divided by pi is exact.
    def dot(a, b):
        return a[0]*b[0]+a[1]*b[1]

    def add(a, b, sign=1):
        return (a[0]+sign*b[0], a[1]+sign*b[1])

    def norm2(a):
        return dot(a, a)

    n = 8
    count = 0
    for edges in product(((1,0), (0,1), (-1,0), (0,-1)), repeat=n):
        if any(sum(axis) for axis in zip(*edges)):
            continue
        vertices = [(0,0)]
        for edge in edges[:-1]:
            vertices.append(add(vertices[-1], edge))
        # Shift to the centroid when testing the final lower bound.
        radius = sum(norm2(a) for a in vertices)
        centered = radius-Fraction(sum(sum(axis)**2 for axis in zip(*vertices)), n)
        lags = [sum(dot(e, edges[(i+j) % n]) for i, e in enumerate(edges))
                for j in range(n+1)]
        alpha = TURN_PRICE*Fraction(n-lags[1], 2*n)
        assert all(value > n*(1-j*alpha) for j, value in enumerate(lags) if j)
        if alpha <= 1:
            assert centered > n*window(alpha, 1)+Fraction("0.032")*Fraction("3.14")*(n-lags[1])/8
        for p in range(2//alpha + 1):
            diffs = [add(vertices[(i+p)%n], v, -1) for i, v in enumerate(vertices)]
            sums = [add(vertices[(i+p)%n], v) for i, v in enumerate(vertices)]
            f = [add(edges[i-1], edges[(i+p)%n], -1) for i in range(n)]
            assert sum(map(norm2, diffs+sums)) == 4*radius
            assert sum(map(norm2, diffs)) == n*p+2*sum((p-j)*lags[j] for j in range(1,p))
            assert sum(dot(u, z) for u, z in zip(sums, f)) == 2*sum(lags[:p+1])
            assert sum(map(norm2, f)) == 2*(n-lags[p+1])
            assert centered > n*window(alpha, p)
        count += 1
    assert count == 4900
    return count


def check_ranges():
    last = {5:11, 7:16, 9:22, 11:27, 13:39, 15:45,
            17:52, 19:58, 21:65, 31:97, 51:162, 101:325}
    for b, stop in last.items():
        for n in range(2*b+1, stop+2):
            p, lower, cost, passed = obstruction(n, b)
            alpha = TURN_PRICE*(b+1)/n
            assert lower == n*max(window(alpha, i) for i in range(2//alpha+1))
            assert passed == (n <= stop)
            if b >= 13 and n > 3*b:
                x = Fraction(n, b)
                h = alpha*x
                assert (n*window(alpha, 1)-cost)/b == x*x/h-15*x/4+h/4+7
        print(f"Window only: b={b:3d}  n={2*b+1:3d}..{stop:3d} certified; {stop+1} inconclusive.")
    _, lower, cost, _ = obstruction(39, 13)
    assert 39*window(TURN_PRICE*14/39, 0) < cost == 26 < lower


def main():
    if len(sys.argv) > 1:
        n, b = map(int, sys.argv[1:])
        p, lower, cost, passed = obstruction(n, b)
        print(f"n={n} b={b} k={n-b}: window p={p}, strict lower cost {lower}, path cost {cost}")
        other = improved_window(n, b)
        if other is not None and other > lower:
            print("With one-step remainder, strict lower cost:", other)
            passed |= other >= cost
        print(f"Every optimum omits {b} edges; Gamma^2={1/cost}." if passed else
              "Inconclusive: no inference that a full-support design is better.")
        return
    if not __debug__:
        raise RuntimeError("Use normal Python without -O.")
    check_angle()
    check_ranges()
    check_remainder()
    print("Closed unit walks checked:", check_window())


if __name__ == "__main__":
    main()
