"""Weighted perimeter and centered-square rearrangement of a grayscale grid.

Usage: python -B grid_deficit.py [input.csv]    or    --self-test
No header. Nonnegative integers, decimals and fractions accepted. Each entry
gives the constant height on a unit square, with zero outside the centered grid.
"""

import argparse
import csv
from fractions import Fraction as F
from io import StringIO
from math import isqrt
from random import Random


def read_grid(stream):
    grid = [[F(s.strip()) for s in row] for row in csv.reader(stream, strict=True)]
    if not grid or not grid[0] or any(len(row) != len(grid[0]) for row in grid):
        raise ValueError("expected a nonempty rectangular CSV without headers")
    if min(map(min, grid)) < 0:
        raise ValueError("negative intensity")
    return grid


def vertical_cost(grid):
    """Integrate |x|+|y| on every vertical edge, including exterior edges."""
    h, w = len(grid), len(grid[0])
    cost8 = F(0)
    for i, row in enumerate(grid):
        y = 2*i - h
        weight8 = (y+2)*abs(y+2) - y*abs(y)
        left = 0
        for j, right in enumerate((*row, 0)):
            cost8 += abs(right-left) * (4*abs(2*j-w) + weight8)
            left = right
    return cost8/8


def layers(grid):
    """Yield (height increment, pixel count k, 4*overlap polynomial at s=√k).

    For a pixel centered at x, d=2|x|-1. Its overlap length with [-s/2,s/2]
    equals ((s-d)_+ - (s-d-2)_+)/2 because s>=1 (also for x=0).
    Products give four signed quadratics activated at integer breakpoints.
    Sweep gray levels downward; both k and floor(s) can only increase.
    O(N log N) arithmetic/comparison operations, O(N) storage.
    """
    h, w = len(grid), len(grid[0])
    pixels = sorted(((v, abs(2*i+1-h)-1, abs(2*j+1-w)-1)
                     for i, row in enumerate(grid) for j, v in enumerate(row) if v),
                    reverse=True)
    buckets = [[0, 0, 0] for _ in range(isqrt(len(pixels))+1)]
    active = 1
    for k, (v, d, e) in enumerate(pixels, 1):
        for a, b, sign in ((d,e,1), (d+2,e,-1), (d,e+2,-1), (d+2,e+2,1)):
            start = max(active, a, b)
            if start < len(buckets):
                p = buckets[start]
                p[0] += sign*a*b
                p[1] -= sign*(a+b)
                p[2] += sign
        dv = v - (pixels[k][0] if k < len(pixels) else 0)
        if dv:
            while (active+1)**2 <= k:
                for j in range(3):
                    buckets[active+1][j] += buckets[active][j]
                active += 1
            yield dv, k, tuple(buckets[active])


def analyze(grid):
    mass = sum(map(sum, grid), F(0))
    if mass <= 0:
        raise ValueError("zero mass: normalized distance is undefined")
    perimeter = vertical_cost(grid) + vertical_cost(list(zip(*grid)))
    gap = perimeter-3*mass
    if gap < 0:
        raise ArithmeticError("inconsistent weighted perimeter")
    lower = upper = F(0)
    scale = 10**32
    for dv, k, (a, b, c) in layers(grid):
        root = isqrt(k*scale**2)
        high = root + int(root**2 != k*scale**2)
        # Equal areas, so symmetric difference = 2*k - 2*overlap.
        base = (4*k - a - c*k)*scale
        lower += dv * max(0, base-max(b*root, b*high))
        upper += dv * min(4*k*scale, base-min(b*root, b*high))
    lower /= 2*scale*mass
    upper /= 2*scale*mass
    if not 0 <= lower <= upper <= 2:
        raise ArithmeticError("inconsistent enclosure")
    # D^2 <= 8*sqrt(2)*gap/mass; compare nonnegative fourth powers.
    bound = 128*(gap/mass)**2
    if lower**4 > bound:
        raise ArithmeticError("stability bound contradicted")
    return mass, perimeter, gap, lower, upper, upper**4 <= bound


def brute(grid):
    """Independent small-grid check: clip each pixel by each level square."""
    h, w = len(grid), len(grid[0])
    mass = sum(map(sum, grid))
    levels = sorted({v for row in grid for v in row if v})
    lo = hi = prev = F(0)
    for level in levels:
        cells = [(i,j) for i,row in enumerate(grid) for j,v in enumerate(row) if v>=level]
        def overlap(radius):
            def length(index, size):
                start = index-F(size, 2)
                return max(0, min(start+1, radius)-max(start, -radius))
            return sum(length(i,h)*length(j,w) for i,j in cells)
        k = len(cells)
        scale = 10**40
        root = isqrt(k*scale**2)
        lo += 2*(level-prev)*(k-overlap(F(root+1,2*scale)))
        hi += 2*(level-prev)*(k-overlap(F(root,2*scale)))
        prev = level
    return lo/mass, hi/mass


def self_test():
    def require(ok):
        if not ok:
            raise AssertionError("grid regression failed")
    for s in ("1,1,1\n1,3,1\n1,1,1", "1/5,.2\n.20,0.2"):
        m,p,g,lo,hi,ok = analyze(read_grid(StringIO(s)))
        require(ok and p == 3*m and g == lo == hi == 0)
    shifted = analyze(read_grid(StringIO("0,0,1")))
    require(shifted == (1, F(11,2), F(5,2), 2, 2, True))
    for s in ("", "1,0\n1", "0,0", "-1", "x", "1/0", "2,,3"):
        try:
            analyze(read_grid(StringIO(s)))
        except (ValueError, ZeroDivisionError, csv.Error):
            continue
        raise AssertionError("invalid grid accepted")
    rng = Random(1729)
    for h in range(1, 7):
        for w in range(1, 7):
            for _ in range(4):
                a = [[F(rng.randrange(6),3) for _ in range(w)] for _ in range(h)]
                a[0][0] += F(1,5)
                result = analyze(a)
                _,_,_,lo,hi,ok = result
                ref_lo, ref_hi = brute(a)
                require(ok and lo <= ref_hi and hi >= ref_lo and hi-lo < F(1,10**28))
                require(analyze(list(zip(*a))) == result == analyze(a[::-1]))
    print("PASS: 144 independent clipping checks; nested, shifted and invalid cases.")


def decimal(x, up=False):
    scale = 10**14
    value = -((-x.numerator*scale)//x.denominator) if up else x.numerator*scale//x.denominator
    return f"{value//scale}.{value%scale:014d}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("csv_file", nargs="?")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    try:
        if args.csv_file:
            with open(args.csv_file, encoding="utf-8-sig", newline="") as f:
                grid = read_grid(f)
        else:
            grid = read_grid(StringIO("1,1,1\n1,3,2\n1,1,1"))
            print("Example: 1,1,1 / 1,3,2 / 1,1,1")
        m,p,g,lo,hi,ok = analyze(grid)
    except (OSError, ValueError, ZeroDivisionError, csv.Error) as exc:
        parser.error(str(exc))
    print("M (mass) =", m, " P (weighted variation) =", p, " Delta=P-3M =", g)
    print("P/M-3 =", g/m)
    print("D = ||f-f*||_1/M in ["+decimal(lo)+", "+decimal(hi, True)+"]")
    print("D^2 <= 8 sqrt(2) Delta/M:", "VERIFIED" if ok else "UNRESOLVED")


if __name__ == "__main__":
    main()
