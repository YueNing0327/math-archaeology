"""Exact checks for towers.md. Python 3.11+, standard library.

  python -B kempe/observability/towers.py
  python -B kempe/observability/towers.py 3 4
  python -B kempe/observability/towers.py 3 10 --sparse-only

k >= 2; b >= 4 is even. The default checks every displayed row sparsely.
Direct full-matrix checks are automatic for n <= 48 and degree <= 1100.
Samples do not prove the universal lower bound for arbitrary curves.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as F

if __package__:
    from .tree import inertia
else:
    from tree import inertia


@dataclass(frozen=True)
class Tower:
    k: int
    b: int

    def __post_init__(self):
        if type(self.k) is not int or self.k < 2:
            raise ValueError("Need integer k >= 2")
        if type(self.b) is not int or self.b < 4 or self.b % 2:
            raise ValueError("Need even integer b >= 4")

    @property
    def a(self):
        return self.b - 1

    @property
    def order(self):
        return 2*self.b**self.k

    @property
    def step(self):
        return (self.order-self.a*self.b)//2

    @property
    def degree(self):
        return self.b+self.step

    @property
    def n(self):
        return (2*self.k+4)*self.a+self.k

    @property
    def j(self):
        return (self.k+2)*self.a+1

    def curve(self):
        """Sparse polynomials: exponent -> exact coefficient."""
        return [{self.a: F(1), self.a+self.step: F(1)},
                {self.b: F(1), self.b+self.step: F(self.b, self.a)},
                *({self.b**i: F(1)} for i in range(2, self.k))]

    def pencil(self, point):
        """Build the original affine pencil, not the polynomial Schur complement."""
        if len(point) != self.k:
            raise ValueError("Expected k parameters")
        x = tuple(map(F, point))
        tail = self.n-self.k
        matrix = [[F(0)]*self.n for _ in range(self.n)]
        cursor = 0

        def chain(z, exponent, coefficient, vector):
            nonlocal cursor
            size = exponent-1
            factor = -1/F(coefficient)
            for i in range(size):
                j = size-1-i
                matrix[cursor+i][cursor+j] = factor
                if j+1 < size:
                    matrix[cursor+i][cursor+j+1] = -factor*z
            for i, v in vector.items():
                matrix[cursor][tail+i] = matrix[tail+i][cursor] = z*v
            cursor += size

        for i, sign in enumerate((1, -1)):
            chain(x[0], self.b, sign, {i: 1})
            chain(x[1], self.a, -sign, {i: 1})
            chain(x[-1], 2*self.b, -F(1, 2) if i == 0 else 1, {i: 1})
        for i in range(2, self.k):
            for sign in (1, -1):
                chain(x[i-1], self.b, F(sign, 2), {0: 1, i: sign})
            matrix[tail+i][tail+i] = F(1)
            matrix[tail][tail+i] = matrix[tail+i][tail] = -x[i]
        assert cursor == tail and matrix == list(map(list, zip(*matrix)))
        return matrix


def combine(*terms):
    result = {}
    for factor, poly in terms:
        for exponent, value in poly.items():
            result[exponent] = result.get(exponent, 0)+factor*value
    return {i: c for i, c in result.items() if c}


def multiply(first, second):
    return combine(*((u, {i+j: v for j, v in second.items()})
                     for i, u in first.items()))


def power(poly, exponent):
    result = {0: F(1)}
    for _ in range(exponent):
        result = multiply(result, poly)
    return result


def derivative(poly):
    return {i-1: i*c for i, c in poly.items() if i and c}


def leading(poly):
    i = min(poly)
    return i, poly[i]


def truncate(curve, degree):
    return [{i: v for i, v in poly.items() if i <= degree} for poly in curve]


def evaluate(curve, t):
    return tuple(sum(c*t**i for i, c in poly.items()) for poly in curve)


def gaps(tower, curve):
    """Return F, G_i, and both slack polynomials in inequality (1)."""
    width = power(curve[-1], 2*tower.b)
    residual = combine((1, power(curve[0], tower.b)), (-1, power(curve[1], tower.a)))
    errors = [combine((1, power(u, tower.b)), (-1, v))
              for u, v in zip(curve[1:-1], curve[2:], strict=True)]
    left = combine((1, residual), (-F(1, 2), width),
                   *((-1, multiply(poly, poly)) for poly in errors))
    right = combine((1, width), (-1, residual))
    return residual, errors, left, right


def verify_orders(tower):
    a, b, d, order = tower.a, tower.b, tower.degree, tower.order
    curve = tower.curve()
    assert len(curve) == tower.k
    assert max(curve[0]) == d-1 and max(curve[1]) == d
    assert all(max(poly) < d-1 for poly in curve[2:])
    residual, errors, left, right = gaps(tower, curve)
    assert leading(residual) == (order, F(b, 2*a))
    assert leading(left) == (order, F(1, 2*a))
    assert leading(right) == (order, F(b-2, 2*a))
    if errors:
        assert leading(errors[0]) == (b*b+tower.step, F(b*b, a))
        assert 2*min(errors[0]) > order and not any(errors[1:])
    x, y = curve[:2]
    cross = combine((b, multiply(derivative(x), y)), (-a, multiply(x, derivative(y))))
    assert leading(cross) == (2*d-2, F(b*tower.step, a))
    assert min(cross) == order+a+b-a*b-1
    assert (min(cross)+2)//2 == d  # ceil((ord H + 1)/2)

    # Drop only the highest correction, or both corrections.
    first = gaps(tower, truncate(curve, d-1))
    assert leading(first[2]) == (a*b+tower.step, F(b))
    assert leading(first[3]) == (a*b+tower.step, F(-b))
    second = gaps(tower, truncate(curve, d-2))
    assert not second[0] and not any(second[1])
    assert leading(second[2]) == (order, F(-1, 2))
    assert leading(second[3]) == (order, F(1))
    return leading(left), leading(right)


def verify_reduction(tower, point, matrix):
    """Independent row elimination at a generic point, retaining the full tail."""
    rows = [line[:] for line in matrix]
    start = tower.n-tower.k
    for j in range(start):
        pivot = next(i for i in range(j, start) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        for i in range(j+1, tower.n):
            if rows[i][j]:
                factor = rows[i][j]/rows[j][j]
                rows[i] = [x-factor*y for x, y in zip(rows[i], rows[j])]
    assert all(not any(line[:start]) for line in rows[start:])
    residual = point[0]**tower.b-point[1]**tower.a
    width = point[-1]**(2*tower.b)
    target = [[F(0)]*tower.k for _ in range(tower.k)]
    target[0][0], target[1][1] = residual-width/2, width-residual
    for i in range(2, tower.k):
        target[i][i] = F(1)
        target[0][i] = target[i][0] = point[i-1]**tower.b-point[i]
    assert [line[start:] for line in rows[start:]] == target


def verify_affine(tower):
    """Check all entries at a signed rational point against the affine basis."""
    k = tower.k
    origin = tower.pencil([0]*k)
    point = [F((-1)**i*(i+1), k+2) for i in range(k)]
    expected = [row[:] for row in origin]
    for q, value in enumerate(point):
        direction = tower.pencil([int(i == q) for i in range(k)])
        for i in range(tower.n):
            for j in range(tower.n):
                if direction[i][j] != origin[i][j]:
                    expected[i][j] += value*(direction[i][j]-origin[i][j])
    matrix = tower.pencil(point)
    assert expected == matrix
    verify_reduction(tower, point, matrix)
    return origin


def verify_inertia(tower):
    n, j = tower.n, tower.j
    origin = verify_affine(tower)
    zero = (j-1, 2, n-j-1)
    up = (j-1, 0, n-j+1)
    down = (j, 0, n-j)
    assert inertia(origin) == zero
    curve = tower.curve()
    for t in (F(1, 2), F(-1, 2)):
        for lost in (0, 1, 2):
            tested = truncate(curve, tower.degree-lost)
            point = evaluate(tested, t)
            assert 0 < max(map(abs, point)) < 1
            check = inertia(tower.pencil(point))
            assert check == (up if not lost else down), (tower, t, lost, check)
            slacks = evaluate(gaps(tower, tested)[2:], t)
            assert sum(value > 0 for value in slacks) == (2 if not lost else 1)
            assert all(slacks)
    print(f"  Full affine check; inertia origin {zero}, improved {up},"
          f" d-1 and d-2 truncations {down} at t=+/-1/2.")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions; do not use -O.")
    parser = ArgumentParser(description="Exact polynomial tower checks (towers.md)")
    parser.add_argument("k", nargs="?", type=int)
    parser.add_argument("b", nargs="?", type=int)
    parser.add_argument("--sparse-only", action="store_true",
                        help="skip dense pencil construction and exact inertia")
    args = parser.parse_args()
    if (args.k is None) != (args.b is None):
        parser.error("Supply both k and b, or neither")
    if args.k is None:
        rows = ((2, 4, 26, 13, 14), (3, 4, 33, 16, 62), (4, 4, 40, 19, 254),
                (5, 4, 47, 22, 1022), (3, 10, 93, 46, 965))
        cases = [Tower(k, b) for k, b, *_ in rows]
        assert tuple((t.k, t.b, t.n, t.j, t.degree) for t in cases) == rows
    else:
        try:
            cases = [Tower(args.k, args.b)]
        except ValueError as error:
            parser.error(str(error))
    for t in cases:
        left, right = verify_orders(t)
        print(f"k={t.k} b={t.b}: n={t.n} j={t.j} degree={t.degree}, "
              f"slacks start at t^{left[0]} with {left[1]} and {right[1]}.")
        if args.sparse_only or t.n > 48 or t.degree > 1100:
            print("  Sparse checks only.")
        else:
            verify_inertia(t)
    print("PASS: exact finite checks; see towers.md for the all-curves proof.")


if __name__ == "__main__":
    main()
