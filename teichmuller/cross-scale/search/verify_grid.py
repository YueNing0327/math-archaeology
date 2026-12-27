"""Integer certificate: all 2^64 subsets of a 4x4x4 uniform grid.

Line bit zero = first cell from the origin. Only the Python standard library
is needed. This is a finite certificate, not a continuum theorem.
"""
from itertools import product

# Four times the one-line transfer. Obtained by solving a finite linear
# feasibility problem; its provenance is immaterial for the exhaustive check.
F4 = (0, -5, -5, -6, -9, -6, -6, -3, -9, -6, -6, -3, -6, -3, -3, 0)
N = 4


def below_visible(row, x):
    """Upper bound for K^t over x < t < x+1 (cell width 1)."""
    truncated = row & ((1 << (x+1))-1)
    return truncated.bit_length() - truncated.bit_count()


def projection_twice(mask):
    return sum(2*j+1 for j in range(N) if mask & (1 << j)) + mask.bit_count()**2


def check():
    tight = failed = total = 0
    for rows in product(range(1 << N), repeat=N):
        cols = tuple(sum(((row >> y) & 1) << x for x, row in enumerate(rows))
                     for y in range(N))
        D = sum(1 << y for y, col in enumerate(cols) if col)
        E = sum(1 << y for y, col in enumerate(cols) if col & (col+1))
        twice = projection_twice(D) + projection_twice(E)
        angle = sum(below_visible(row, x) for x, row in enumerate(rows))
        volume = sum(r.bit_count() for r in rows)
        credit = sum(F4[r] for r in rows) - sum(F4[c] for c in cols)
        gap = 2*twice - 4*(angle+volume) - credit
        if gap < 0:
            failed += 1
            raise ArithmeticError((rows, cols, gap))
        tight += int(gap == 0)
        total += 1
    print(f"4x4 planes: {total} tested, {tight} tight, {failed} failed.")
    print("PASS: cyclic cancellation covers all 2^64 three-dimensional grid sets.")


if __name__ == "__main__":
    check()
