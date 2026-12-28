"""Exact finite checks for ring-edge-example.md; no polynomial or Airy library."""
from fractions import Fraction as Q

from verify_winding import Interval, log_bounds, require, show


def to_right(n, x):
    # P_(j+1) = x P_j - (j/n) P_(j-1) for the monic rescaled Hermites.
    # Evaluate (n*b)^j P_j(a/b) using integers only.  By interlacing,
    # variations count roots strictly to the right (ignore zero entries).
    a, b = x.numerator, x.denominator
    u, v = a*n, b*b*n
    prev, cur = 0, 1
    positive = True
    changes = 0
    for j in range(n):
        prev, cur = cur, u*cur-j*v*prev
        if cur:
            changes += (cur > 0) != positive
            positive = cur > 0
    return changes


def root(n, from_right, steps=58):
    lo, hi = Q(-3), Q(3)
    for _ in range(steps):
        mid = (lo+hi)/2
        if to_right(n, mid) >= from_right:
            lo = mid
        else:
            hi = mid
    require(to_right(n, lo) == from_right and to_right(n, hi) == from_right-1,
            "unisolated Hermite root")
    return Interval(lo, hi)


def outward(I, scale=10**24):
    return Interval(Q(I.lo*scale//1, scale), Q(-((-I.hi)*scale//1), scale))


def covers_zero(I):
    return I.lo <= 0 <= I.hi and I.hi-I.lo < Q(1, 10**8)


def grid_test(n):
    # A translated grid of spacing 1/n^2.
    points = [root(n, j) for j in range(n, 0, -1)]
    h = Q(1, n*n)
    grid = []
    for p in points:
        y = h*(round(p.lo/h-Q(1, 3))+Q(1, 3))
        require(y-h/2 <= p.lo <= p.hi <= y+h/2, "rounding undecided")
        grid.append(y)
    one = Interval(Q(1), Q(1))
    squares = [0*one for _ in points]
    forces = [0*one for _ in points]
    energy = Q(n, 4)*sum((one*y-p)*(one*y+p) for p, y in zip(points, grid))
    for i, p in enumerate(points):
        for j in range(i+1, n):
            gap = points[j]-p
            require(gap.lo > 0 and gap.hi**3*n*n <= 320*(j-i)**2, "pair bound")
            inverse = one/gap
            forces[i] -= outward(inverse)
            forces[j] += outward(inverse)
            squares[i] += outward(inverse*inverse)
            squares[j] += outward(inverse*inverse)
            ratio = (grid[j]-grid[i])*inverse
            require(Q(1, 2) <= ratio.lo <= ratio.hi <= Q(3, 2), "grid stretch")
            energy -= Interval(log_bounds(ratio.lo).lo, log_bounds(ratio.hi).hi)
    for p, force, square in zip(points, forces, squares):
        require(covers_zero(force-Q(n, 2)*p), "finite force")
        require(covers_zero(square+Q(n, 3)+Q(n*n, 12)*(p*p-4)), "individual sum")
    require(covers_zero(sum(squares)-Q(n*n*(n-1), 4)), "overall sum")
    bound = n*n*h*h*(Q(1, 16)+Q(n-1, 4))
    require(0 < energy.lo <= energy.hi <= bound, "grid energy")
    print("N", n, "grid gap", show(energy, 10), "analytic ceiling", str(bound))


def main():
    for n in (8, 27, 64):
        grid_test(n)
    last = Q(0)
    for m in (2, 3, 4, 5, 6, 8, 10):
        n = m**3
        position = m*m*(-root(n, 1, 37)+2)
        # Reference for |a_1|: verify_ring_airy.py. Only a finite trend.
        require(last < position.lo <= position.hi < Q("2.33810741045"),
                "sampled outermost particle")
        last = position.hi
        print("N", n, "scaled rightmost particle", show(position, 7))
    print("PASS: finite enclosures only; no inference of monotonicity or universality.")


if __name__ == "__main__":
    main()
