"""Exact checks for heat-variance channel compression, Python 3.10+.

python -B kempe/curve-rank/signals.py
python -B kempe/curve-rank/signals.py 12 2

The optional two inputs are the bandwidth K and the number of distinct
full-ring snapshots. The test times are 0, log(2), 2 log(2), ...
No floating point or external package is used.
"""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations_with_replacement
from math import factorial, gcd, isqrt


def full_dimension(K, frames):
    """Rank of the linear map on arbitrary real symmetric matrices."""
    n = 2*K+1
    L = min(K+1, frames)
    return L*(2*n+1-2*L)


def product_rank(K, h, mask, times):
    """Column rank of all unordered products of evolved z^j * mask.

    The times are integer multiples of log(2). Multiply every output row
    at time t by 2**(2*t*K*K) to get integers. A column is sparse in the
    (time, spatial-frequency) basis. Eliminate using integer operations.
    """
    assert max(map(abs, mask))+h <= K
    pivots = {}
    for j, k in combinations_with_replacement(range(-h, h+1), 2):
        column = {}
        for a, ca in mask.items():
            for b, cb in mask.items():
                u, v = j+a, k+b
                for t in times:
                    row = (t, u+v)
                    value = (ca*cb) << (t*(2*K*K-u*u-v*v))
                    column[row] = column.get(row, 0) + value
        while column:
            row = min(column)
            if row not in pivots:
                pivots[row] = column
                break
            first = pivots[row]
            x, y = first[row], column[row]
            updated = {key: x*column.get(key, 0)-y*first.get(key, 0)
                       for key in first.keys() | column.keys()}
            common = gcd(*updated.values())
            if not common:
                break
            column = {k: a//common for k, a in updated.items() if a}
    return len(pivots)


def parameters(K, frames):
    """Largest p=2h+1 in the constructive lower bound; frames >= 2."""
    T = frames-1
    for h in range(K, -1, -1):
        p = 2*h+1
        H = h//T
        if h+p*H <= K:
            return h, p, H
    raise AssertionError("h=0 is always admissible")


def witness(K, frames):
    h, p, H = parameters(K, frames)
    mask = {p*(2*i-H): 1 for i in range(H+1)}
    if h+p*H < K:
        # Multiple of 2*cos((K-h)x) dominates at alternating extrema.
        mask[K-h] = mask[h-K] = H+2
    target = p*(p+1)//2
    observed = product_rank(K, h, mask, range(1, frames))
    return p, mask, observed, target


def error_example():
    # x = exp(-2t). Entries encode the spatial mean and cos(6 theta) term.
    x = Fraction(1, 2)
    single = (2*x**9, 2*x**9)
    double = (2*(x**4+x**16), 4*x**10)
    target = tuple(a+b for a, b in zip(single, double))
    two = tuple(Fraction(3, 2)*a for a in double)
    one = tuple(3*a for a in single)
    error = lambda y: sum(abs(u-v) for u, v in zip(y, target))
    assert error(two) == Fraction(3969, 65536) and error(one) == 2*error(two)
    print("K=4, first frame exact: optimal two-channel error", error(two))


def integer_determinant(a):
    """Fraction-free elimination for the small interpolation blocks."""
    previous = 1
    for k in range(len(a)-1):
        pivot = a[k][k]
        assert pivot
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                value = pivot*a[i][j] - a[i][k]*a[k][j]
                a[i][j], remainder = divmod(value, previous)
                assert remainder == 0
        previous = pivot
    return a[-1][-1]


def interpolation_blocks():
    # t=log(2); clear denominators by multiplying every row by 2**scale.
    tested = 0
    for p in (3, 5, 7):
        h, N = (p-1)//2, p*p
        B, D = (p*N-1)//2, p**4
        scale = (B+h)**2
        assert 2*factorial(p) <= 1 << (2*N)
        assert 16*p*N*factorial(p) <= 1 << ((D-h)**2-p*scale)
        for beta in range(-(N//2), N//2+1):
            entries = [[1 << (scale-(beta+a*N+j)**2) for a in range(-h,h+1)]
                       for j in range(-h,h+1)]
            least = sum((beta-j*N+j)**2 for j in range(-h,h+1))
            assert 2*abs(integer_determinant(entries)) >= 1 << (p*scale-least)
            tested += 1
    print("Relative-error construction, interpolation blocks:", tested)


def check():
    if not __debug__:
        raise RuntimeError("Use Python without -O to run checks.")
    error_example()
    interpolation_blocks()
    checked = 0
    for K in range(1, 9):
        for L in range(1, K+2):
            assert product_rank(K, K, {0: 1}, range(L)) == full_dimension(K, L)
            checked += 1
    print("Full-ring data dimensions:", checked)
    checked = 0
    for h in range(1, 7):
        for T in range(1, h+2):
            K0 = h + (2*h+1)*(h//T)
            for K in ((K0, K0+1) if h <= 4 else (K0,)):
                p, mask, observed, target = witness(K, T+1)
                assert p >= 2*h+1 and observed == target, (K, T, mask, observed)
                checked += 1
    print("Masks with independent products after the first frame:", checked)
    checked = 0
    for K in range(1, 19):
        n = 2*K+1
        for period in range(1, 4*K+2):
            nodes = {(j*j+k*k, (j+k) % period)
                     for j, k in combinations_with_replacement(range(-K, K+1), 2)}
            assert (len(nodes) == n*(n+1)//2) == (period//gcd(2, period) > 2*K)
            checked += 1
    print("Moving-probe alias checks:", checked)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("inputs", nargs="*", type=int)
    args = parser.parse_args()
    if not args.inputs:
        check()
        return
    if len(args.inputs) != 2:
        parser.error("Provide K and the number of frames.")
    K, L = args.inputs
    if K < 1 or L < 1:
        parser.error("K and the number of frames must be positive.")
    n = 2*K+1
    print("Real coefficient dimension:", n)
    print("Independent data:", full_dimension(K, L))
    if L == 1 or L >= K+1:
        print("Exact worst-case channel count:", 2 if L == 1 else n)
        return
    p, mask, observed, target = witness(K, L)
    print("Worst-case upper bound:", (isqrt(1+8*full_dimension(K, L))-1)//2)
    print("First-frame mask, frequency:coefficient:", dict(sorted(mask.items())))
    print("Subspace dimension:", p, "product rank:", observed, "of", target)
    if observed == target:
        print("Certified lower bound at times j log(2):", p)
    else:
        print("This mask and schedule give no certificate at the proposed rank.")


if __name__ == "__main__":
    main()
