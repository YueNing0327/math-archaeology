"""Directed enclosures for levels.md (Python 3.11+, standard library).

Run python -B verify_levels.py next to verify_winding.py.  The counts are
for the ideal T=1 sequence, not for fields obtained by solving a PDE.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import count

from verify_winding import Interval, require, show


SCALE = 10**40


def floor_cube_root(value):
    """Bisection with integers only."""
    lo, hi = 0, 1 << ((value.bit_length()+2)//3)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**3 <= value:
            lo = mid
        else:
            hi = mid
    require(lo**3 <= value < (lo+1)**3, "cube root bracket")
    return lo


def constant_bounds(root=10, order=10):
    """C = sum k^(1/3)/(k(k+1)), with a power-sum tail after root^3."""
    cutoff = root**3
    p = Q(5, 3)
    ratio = (p+order)/cutoff
    require(root > 0 and order >= 0 and ratio < 1, "tail ratio")
    # Each term rounded down in SCALE units loses less than one unit.
    head = sum(floor_cube_root(k*SCALE**3)//(k*(k+1))
               for k in range(1, cutoff+1))
    result = Interval(Q(head, SCALE), Q(head+cutoff, SCALE))

    def integral(j):
        # Integral from cutoff to infinity of x^(-p-j).
        return Q(1, root**(2+3*j))/(p+j-1)

    # S[j] = sum_{k>cutoff} k^(-p-j). On each [k-1,k], expand
    # (k-t)^(-p-j) about t=0 and integrate from t=0 to t=1.
    sums = {}
    for j in range(order, -1, -1):
        remainder = Interval(integral(j), integral(j))
        coefficient = Q(1)
        for m in range(1, order-j+1):
            coefficient *= (p+j+m-1)/(m+1)
            remainder = remainder - sums[j+m]*coefficient
        # First omitted term has j+m=order+1. Replacing every S by
        # its integral majorant gives successive ratios <= ratio.
        coefficient *= (p+order)/(order-j+2)
        bound = coefficient*integral(order+1)/(1-ratio)
        sums[j] = Interval(remainder.lo-bound, remainder.hi)
        require(0 < sums[j].lo <= sums[j].hi <= integral(j), "power sum")
        result = result + (-1)**j*sums[j]
    # Geometric series for 1/(1+1/k), through order.
    return result.widen(integral(order+1))


@lru_cache(maxsize=4096)
def level_units(n):
    """Enclose SCALE*(cosh(2/(2*n-1))-1) using integer endpoints."""
    require(n >= 1, "positive index")
    square = (2*n-1)**2
    lo = hi = 0
    term_lo = term_hi = SCALE
    for k in count(1):
        den = square*(2*k-1)*(2*k)
        term_lo = (4*term_lo)//den
        term_hi = (4*term_hi+den-1)//den
        lo += term_lo
        hi += term_hi
        if term_hi <= 1:
            # After k>=1 the ratio is at most 4/(3*4) = 1/3.
            return lo, hi+1


def optimal_count(h):
    """Greedy separation and diameter-h cover, including the infinite tail."""
    units = Q(h)*SCALE
    require(units > 0 and units.denominator == 1, "exact threshold in units")
    threshold = units.numerator
    anchor = 1
    for size in count(1):
        lo, hi = level_units(anchor)
        if hi <= threshold:
            return size, anchor
        require(lo > threshold, ("tail decision unresolved", anchor))

        def separated(index):
            candidate_lo, candidate_hi = level_units(index)
            if lo-candidate_hi > threshold:
                return True
            require(hi-candidate_lo <= threshold,
                    ("strict separation unresolved", anchor, index))
            return False

        # Find the very first gap >h from this anchor. Since f_anchor>h
        # and the levels decrease to zero, doubling always brackets it.
        left, right = anchor, anchor+1
        while not separated(right):
            left, right = right, anchor+2*(right-anchor)
        while right-left > 1:
            mid = (left+right)//2
            if separated(mid):
                right = mid
            else:
                left = mid
        anchor = right


def main():
    enclosure = constant_bounds()
    print("C in", show(enclosure, 25))
    require(Q("1.4158993539463900846406060") <= enclosure.lo
            <= enclosure.hi <= Q("1.4158993539463900846406061"),
            "published interval for C")
    print("T=1: h | X | maximum strict packing | last selected index")
    published = {3: (15, 79), 6: (142, 962), 9: (1416, 24350),
                 12: (14159, 841477), 15: (141590, 28308117)}
    for power, expected in published.items():
        size, last = optimal_count(Q(1, 10**power))
        require((size, last) == expected, ("published count", power))
        print(f"1e-{power} | {10**(power//3)} | {size} | {last}")
    print("PASS: directed bounds and strict comparisons, ideal levels only.")


if __name__ == "__main__":
    main()
