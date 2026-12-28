"""Exact Taylor jets of a fixed-pivot four-bar cascade; no external packages.

From the repository root: python -B kempe/toggle/contact.py
A jet stores derivatives at zero, not the coefficients divided by factorials.
"""
from fractions import Fraction
from math import comb, factorial


def convolution(a, b, n, interior=False):
    """n-th derivative of a product, optionally omitting both endpoint terms."""
    indices = range(1, n) if interior else range(n + 1)
    return sum(comb(n, j) * a[j] * b[n-j] for j in indices if a[j] and b[n-j])


class Jet:
    def __init__(self, derivatives):
        self.data = tuple(derivatives)

    def __eq__(self, other):
        return self.data == self.coerce(other).data

    def coerce(self, other):
        if isinstance(other, Jet):
            assert len(self.data) == len(other.data)
            return other
        return Jet((other,) + (0,) * (len(self.data) - 1))

    def __add__(self, other):
        return Jet(x + y for x, y in zip(self.data, self.coerce(other).data))

    __radd__ = __add__

    def __neg__(self):
        return Jet(-x for x in self.data)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if not isinstance(other, Jet):
            return Jet(other * x for x in self.data)
        assert len(self.data) == len(other.data)
        return Jet(convolution(self.data, other.data, n) for n in range(len(self.data)))

    __rmul__ = __mul__

    def reciprocal(self):
        assert self.data[0] == 1
        values = [1]
        for n in range(1, len(self.data)):
            values.append(-sum(comb(n, j) * self.data[j] * values[n-j]
                               for j in range(1, n + 1)))
        return Jet(values)

    def leading(self, order, coefficient):
        assert order < len(self.data) and coefficient != 0
        assert not any(self.data[:order])
        assert self.data[order] == coefficient * factorial(order)


def plus(a, b):
    return a[0] + b[0], a[1] + b[1]


def minus(a, b):
    return a[0] - b[0], a[1] - b[1]


def scaled(c, a):
    return c * a[0], c * a[1]


def turn(pair, vector):
    """Rotate vector through an angle with given cosine and sine."""
    c, s = pair
    x, y = vector
    return c * x - s * y, s * x + c * y


def determinant(a, b):
    return a[0] * b[1] - a[1] * b[0]


def squared(a, b):
    x, y = minus(a, b)
    return x*x + y*y


def selector(c, ref, b, d):
    displacement = minus(c, ref)
    return determinant(plus(displacement, scaled(2, minus(ref, b))),
                       plus(displacement, scaled(2, minus(ref, d))))


def check_general_identities():
    count = 0
    for b, d in [((5, 3), (-1, 2)), ((1, 2), (1, -1)), ((-3, 4), (4, 0))]:
        r = minus(b, d)
        x = squared(b, d)
        for c in [(0, 2), (1, 5), (7, -2), minus(scaled(2, b), d)]:
            # Reflect by projecting onto the line; do not use the selector formula.
            w = minus(c, d)
            foot = plus(d, scaled(Fraction(r[0]*w[0] + r[1]*w[1], x), r))
            other = minus(scaled(2, foot), c)
            assert all(squared(c, z) == squared(other, z) for z in (b, d))
            j = selector(c, c, b, d)
            assert selector(other, c, b, d) == 0
            assert j == -4 * determinant(r, minus(c, d))
            assert 4*x*squared(c, other) == j*j
            for p in [(3, 2), (-4, 6), (0, 0), foot]:
                assert x * (squared(c, p) - squared(other, p)) == (
                    -j * determinant(r, minus(d, p)))
                count += 1
    print(f"General reflection and distance identities: {count} rational tests.")


def stage(pair, sign):
    """Output (u,v); coupler vector (g,h)=(2+sign*v-c, sign*(1-u)-s)."""
    c, s = pair[0].data, pair[1].data
    u, v, g, h = [1], [0], [1], [0]
    for n in range(1, len(c)):
        # Both u^2+v^2 and g^2+h^2 equal 1. At order n the missing terms
        # are 2*u[n] and 2*g[n] respectively, since v[0]=h[0]=0.
        for first, second in ((u, v), (g, h)):
            interior = sum(convolution(z, z, n, interior=True) for z in (first, second))
            assert interior % 2 == 0
            first.append(-interior // 2)
        v.append(sign * (g[n] + c[n]))
        h.append(-sign * u[n] - s[n])
    return Jet(u), Jet(v)


def check_depth(depth):
    length = 2**depth
    order = 2*length + 2
    angles = [(Jet((1, 0, -1, 0)[i % 4] for i in range(order + 1)),
               Jet((0, 1, 0, -1)[i % 4] for i in range(order + 1)))]
    centers, axes, tips = [(0, 0)], [(1, 0)], []
    for j in range(depth + 1):
        pivot, axis, angle = centers[j], axes[j], angles[j]
        tip = plus(pivot, turn(axis, angle))
        tips.append(tip)
        assert squared(tip, pivot) == 1
        if j:
            assert squared(tip, tips[j-1]) == 1
        if j >= 2:
            assert minus(pivot, centers[j-2]) == (1, -1)
        angle[1].leading(2**j, (-1)**j)
        if j != depth:
            sign = (-1)**j
            centers.append(plus(pivot, turn(axis, (2, sign))))
            axes.append(turn(axis, (0, -sign)))
            angles.append(stage(angle, sign))

    o, axis, d = centers[-1], axes[-1], tips[-1]
    b = plus(o, scaled(2, axis))
    r = minus(b, d)
    x = squared(b, d)
    inverse = x.reciprocal()
    assert x * inverse == 1
    ref, crossed = plus(b, minus(d, o)), plus(o, scaled(3*inverse, r))
    for c in (ref, crossed):
        assert squared(c, b) == 1 and squared(c, d) == 4
        assert selector(c, ref, b, d) == 2 * determinant(minus(c, o), r)

    sign = (-1)**depth
    j0 = selector(ref, ref, b, d)
    assert selector(crossed, ref, b, d) == 0
    assert j0 == -8*angles[-1][1]
    j0.leading(length, -8*sign)
    for c in (ref, crossed):
        # Cross-check z and J without dividing out a vanishing quantity.
        displacement = minus(c, ref)
        z = determinant(r, displacement) * inverse
        assert displacement == scaled(z, turn((0, 1), r))
        assert z * (2*x*z - j0) == 0
        current = selector(c, ref, b, d)
        assert current == j0 - 2*x*z and current * (current - j0) == 0
    normal = turn((0, 1), axis)
    delta = minus(ref, crossed)
    assert 4*x*squared(ref, crossed) == j0*j0
    determinant(axis, delta).leading(length, 4*sign)
    assert all(not any(z.data[:length]) for z in delta)
    assert squared(ref, o) == 10 - x and squared(crossed, o) == 9*inverse

    def gap(p):
        difference = squared(ref, p) - squared(crossed, p)
        assert difference * x == -j0 * determinant(r, minus(d, p))
        return difference

    gap(o).leading(2*length, 16)
    gap(plus(o, normal)).leading(length, -8*sign)
    assert gap(minus(scaled(2, d), b)) == 0  # always on the line BD

    marker_start = plus(o, scaled(4*depth + 4, axis))
    orders = []
    for j in range(depth):
        offset = minus(marker_start, centers[j])
        assert determinant(offset, axes[j]) != 0
        marker = plus(centers[j], turn(angles[j], offset))
        assert squared(marker, centers[j]) == squared(marker_start, centers[j])
        assert squared(marker, tips[j]) == squared(offset, axes[j])
        projection = offset[0]*axis[0] + offset[1]*axis[1]
        assert projection > 0
        exponent = length + 2**j
        gap(marker).leading(exponent, -8 * (-1)**(depth+j) * projection)
        orders.append(exponent)

    print(f"d={depth}, rods={2*depth+3}, jet through {order}: "
          f"joint/off-axis {length}; moving markers {orders}; internal {2*length}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled, without -O.")
    check_general_identities()
    for number_of_stages in range(7):
        check_depth(number_of_stages)
