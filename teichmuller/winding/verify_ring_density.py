"""Exact scalar certificates and finite checks for ring-density.md.

Run python -B verify_ring_density.py (Python 3.11+, standard library).
The analytic argument, not this finite test, gives the asymptotic theorem.
No floating-point operations or searches for winning words are used.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt

from verify_winding import PI, log_bounds, require
from verify_ring import UNIT, costs


def c_squared_bounds(n):
    """Bounds for C^2 from the squared Taylor coefficients, section 7."""
    total, term = Q(0), Q(1)
    for j in range(n):
        total += term
        term *= Q(4*j+1, 4*j+4)**2
    lower = Q(3, 4)
    upper = Q(18*n+18, 24*n+15)
    require(24*lower-18 == 0 and 15*lower-18 < 0, "tail minorant")
    require(24*upper-18 > 0 and (24*upper-18)*n+15*upper-18 == 0,
            "tail majorant")
    return tuple((total+(2*n+c)*term)**2/2 for c in (lower, upper))


def sine_bounds(x):
    """0 < x < 1; alternating lower and upper sums through degrees 15 and 17."""
    require(0 < x < 1, "sine argument")
    total = term = x
    for j in range(1, 9):
        term *= -x*x / ((2*j)*(2*j+1))
        total += term
    return total-term, total


def constants():
    lo, hi = c_squared_bounds(512)
    require(Q(".834626840")**2 < lo < hi < Q(".834626843")**2, "C bounds")
    left, right = Q(".0450104750"), Q(".0450104753")
    require(sine_bounds(left*PI.hi)[1] < PI.lo/(32*hi) and
            PI.hi/(32*lo) < sine_bounds(right*PI.lo)[0], "density bounds")
    require(Q(9, 200) < left < right < Q(1, 3), "density threshold")
    print("PASS: .834626840 < C < .834626843, .0450104750 < c_* < .0450104753")


def reference(k):
    """Build signs; compare cyclic partial sums with the extended formulas."""
    require(k >= 65 and k % 2 == 1, "reference range")
    m, b = k//2, (k//2) % 2
    h = isqrt(isqrt(k//8))
    a = 2*h+1
    require(8*h**4 <= k < 8*(h+1)**4 and a <= m, "cutoff")
    require(k > 5*h**4+h*h and 4*((h+1)**2+2*(h+1)) < k, "arithmetic margins")

    def rounded(j):
        return (2*j*(j-b)+k)//(2*k)

    def extended(i):
        j, parity = divmod(i, 2)
        return 2*(k*rounded(j)-j*(j-b)) + parity*(m+b-2*j)

    signs = [1]
    for j in range(1, m+1):
        s = 2*(rounded(j)-rounded(j-1))-1
        require(s in (-1, 1), "sign")
        signs.extend((s, -s))
    # All values below are scaled by k. No seam extension is used here.
    height, first, V = 0, 0, []
    for sign in signs:
        V.append(height)
        first += k*sign-1
        height += first-(m-b)
    require(first == height == 0 and 3*max(map(abs, V)) <= 5*k, "periodicity")
    for i in range(-a, k+a):
        require(extended(i) == V[i % k], ("seam", k, i))
    for i in range(k):
        j = i//2
        for r in range(1, a+1):
            p = r//2
            second = rounded(j+p)+rounded(j-p)-2*rounded(j)
            require(abs(second) <= 1, ("rounded curvature", k, j, p))
            expected = 2*second
            if r % 2:
                if i % 2:
                    expected += 2*(rounded(j+p+1)-rounded(j+p))-1
                else:
                    expected += 1-2*(rounded(j-p)-rounded(j-p-1))
            actual = V[(i+r) % k]+V[(i-r) % k]-2*V[i]
            require(actual == k*expected-r*r and abs(expected) <= 2+r % 2,
                    ("symmetric offset", k, i, r))
    return signs


def check_product(k, signs):
    """Verify (6) directly from both groups' scaled log-chord sums."""
    weights, width, _ = costs(k)
    m = k//2
    a = 2*isqrt(isqrt(k//8))+1
    eta = Q(1, m)+Q(3*a, k)+Q(14, 3*a)
    worst = 0
    for sign in (-1, 1):
        group = [i for i, s in enumerate(signs) if s == sign]
        worst += max(sum(weights[abs(i-j)]+width for j in group if i != j)
                     for i in group)
    require(-Q(worst, UNIT) >= log_bounds(Q(k*k, 16)).hi-eta, ("product", k))


def check_defects(k, ones):
    """Signs of real parts in the original index convention, then unwrap."""
    m = k//2
    B = set(range(k)).difference(ones)
    e = [int(i in B)+int((i+1) % k in B)-1 for i in range(k)]
    plus = [i for i, t in enumerate(e) if t == 1]
    minus = [i for i, t in enumerate(e) if t == -1]
    p = len(plus)
    require(len(minus) == p-1, "edge counts")
    for i in plus:
        lhs = [0]*(m+1)
        rhs = [2]*(m+1)
        for u in (i, (i+1) % k):
            for j in B:
                if j != u:
                    lhs[min(abs(j-u), k-abs(j-u))] += 1
        for j, coefficient in enumerate(e):
            if j != i:
                rhs[min(abs(j-i), k-abs(j-i))] += coefficient
        require(lhs[1:] == rhs[1:], ("chord exponents", k, ones, i))
    phi = sum(minus)-sum(plus)
    positive = []
    for i in plus:
        shift, angle = divmod(phi+i+m, k)
        # The sign of the real part is the product of the sine-factor
        # sign and the sign of cos(pi*(phi+i)/k). There are no zero cosines.
        after = sum(j > i for j in plus+minus)
        if (after+shift) % 2 == 0:
            positive.append(angle-m)
    positive.sort()
    kept = [v for j, v in enumerate(positive) if j == 0 or v-positive[j-1] >= 4]
    require(kept and 2*len(positive) <= p+len(kept) and
            all(v-u >= 4 for u, v in zip(kept, kept[1:])),
            ("positive residue spacing", k, ones))


def main():
    constants()
    sizes = sorted(set(range(65, 502, 2)) |
                   {8*h**4+offset for h in (2, 3, 4, 6) for offset in (-1, 1)})
    direct = {65, 67, 129, 257}
    for k in sizes:
        signs = reference(k)
        if k in direct:
            check_product(k, signs)
    require(direct <= set(sizes), "product samples")
    print(f"PASS: seam and curvature for {len(sizes)} sizes, direct product bounds {sorted(direct)}")
    count = 0
    for k in range(3, 16, 2):
        for ones in combinations(range(k), k//2):
            check_defects(k, ones)
            count += 1
    print(f"PASS: chord exponents and real-part spacing on {count} labeled words")


if __name__ == "__main__":
    main()
