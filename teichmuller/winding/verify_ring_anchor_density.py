"""Exact checks for the short physical-input witnesses and the density bound.

Use python -B verify_ring_anchor_density.py (also works with -O).
D(N,r) counts guaranteed common indices, with independence within each
sequence, not joint independence of C and s, which differ by rationals.
"""
from math import gcd, lcm

from verify_ring_edge_depth_finite import Transfer, insert, require, small_bracket
from verify_ring_order_two import conditions, expand


def seeds():
    """Leading symbols (degree in b, degree in V, scaled coefficient)."""
    def bracket(a, b):
        d, h, c = a
        e, k, f = b
        return d+e-1, h+k+1, (d*k-e*h)*c*f

    # A has symbol (5,3,-5/16). Suppress its nonzero scalar and the
    # common factors in E,F and the Poisson bracket. Signs are immaterial.
    def leaf(m, count):
        row = (m, 0, 1)
        for _ in range(count):
            row = bracket((5, 3, -1), row)
        return row

    terms = expand(conditions())
    result = []
    for shift in (0, 1):
        value = 0
        for (i, j, k), coeff in terms.items():
            inside = bracket(leaf(3, j), leaf(5, k))
            d, h, c = bracket(leaf(3, i+shift), inside)
            require((d, h) == (109+4*shift, 102+4*shift), "homogeneous seed")
            value += coeff*c
        require(value != 0, ("initial symbol", shift))
        result.append((d, h, value))
    return result, bracket


def check_short_chains():
    (base, shifted), bracket = seeds()
    z = bracket(base, (3, 0, 1))
    require(z[2] != 0, "Z_1")
    d, h = base[:2]
    dd, dh = d-1, h+1
    require((dd, dh) == (108, 103), "affine step")
    # At r=1 these are Z_1 and X_{1,1}. Their determinants with L_0
    # are affine in r-1. A nonintegral zero rules out every later failure.
    slope = d*dh-h*dd
    for (u, v, _), expected in ((z, -95), (shifted, 28)):
        initial = d*v-h*u
        require((initial, slope) == (expected, 211), "determinant")
        require(initial % slope, "nonintegral zero")
    require(z[:2] == (111, 103) and shifted[:2] == (113, 106), "two chains")
    # [Z_r,F] multiplies the leading scalar by a nonzero multiple of 103r.
    added = bracket(z, (5, 0, 1))
    require(added[:2] == (115, 104) and added[2] != 0 and dh > 0, "add F")
    require(sum(shifted[:2]) == sum(added[:2]) == 219, "same weight")
    require(shifted[0] != added[0], "different momentum degrees")
    # The delayed upper bound w+d-3 is affine, with slope 319.
    def delayed(row):
        return sum(row[:2])+row[0]-3
    require(2*dd+dh == 319, "slope of w+d-3")
    require(delayed(z) == 319+3 and delayed(added) == 319+12, "intercepts")
    require(z[0] >= 4 and shifted[0] >= 4, "immediate cases fit as well")
    print("PASS: det = 211*(r-1)-95, position <= 319*r+3, first branch <= 319*r+12.")


def residual_sign():
    """An actual weight-12 example with P_X y=0 but P_X b nonzero.

    Source 0 reads y and source 1 reads -b. Insert directly in all words
    of residual weight 1 or 2, before taking any quotient by products.
    """
    first, second = small_bracket(3, 9), small_bracket(5, 7)
    t = Transfer(12)
    a, b = t.project(first, 0), t.project(second, 0)
    denominator = lcm(a.denominator, b.denominator)
    a, b = int(a*denominator), int(b*denominator)
    divisor = gcd(a, b)
    require(divisor > 0, "nonzero position functional")
    cut = [(b//divisor)*u-(a//divisor)*v for u, v in zip(first, second)]
    minus_momentum = t.project(cut, 1)
    require(t.project(cut, 0) == 0 and minus_momentum != 0, "momentum witness")
    for n in (1, 2):
        transfer = Transfer(12+n)
        for i in range(1 << n):
            word = [int(k == i) for k in range(1 << n)]
            actual = transfer.project(insert(word, cut, n, 12), 0)
            expected = minus_momentum if (n, i) == (2, 2) else 0
            require(actual == expected, ("residual", n, i, actual, expected))
    print("PASS: position reads -P_X b times zeta(2); all other residual words vanish.")


def degree_range(R):
    """Parameter t=(degree-108*r-1)/2 in the interval certificate."""
    return (R+6)//4, (2*R-6)//5


def contribution(R):
    low, high = degree_range(R)
    return max(1, high-low+1-2)


def check_all_ranges():
    # Start via independent exhaustive search. For R>=51 there are at
    # least six consecutive t. Adding 5 to i, or 8 to v, increases R by
    # 40 and t by 10 or 16. The two translates cover the next interval.
    for R in range(27, 91):
        low, high = degree_range(R)
        achievable = set()
        for i in range(1, R//8+1):
            for u in range((R-8*i)//3+1):
                v, rem = divmod(R-8*i-3*u, 5)
                t = 2*i+u+2*v
                if not rem and t <= high:
                    achievable.add(t)
        interval = set(range(low, high+1))
        require(interval <= achievable and len(achievable) >= contribution(R)+2, R)
        if R >= 51:
            require(len(interval) >= 6, "overlapping or adjacent translates")
            lo, hi = degree_range(R+40)
            require((lo, hi) == (low+10, high+16), "translation")
            require({t+s for t in interval for s in (10, 16)} == set(range(lo, hi+1)),
                    "next interval")
    print("PASS: closed interval and at least three different degrees for all R >= 27.")


def blocks(limit, level):
    require(limit >= 0 and level >= 1, "domain")
    while True:
        R = 5*(limit-319*level)//9
        if R < 28:
            return
        start = 211*level+R
        count = 0
        for t in (R, R-1):
            weight = 211*level+t
            maximum = 108*level+1+2*degree_range(t)[1]
            # The common index is w+m, m even and 2 <= m <= d_max-3.
            first, last = weight+2, weight+maximum-3
            require(start < first <= last <= limit, "disjoint block")
            require((first-last) % 2 == 0 and (last-first)//2+1 >= contribution(t),
                    "parity capacity")
            count += contribution(t)
        yield start, limit, R, count
        limit = start


def density_bound(limit, level):
    return sum(row[3] for row in blocks(limit, level))


def density_certificate():
    # H=N-319*r. The step is taken iff H>=51. For H>=58 the increments
    # H->H+36, R->R+20, M->M+3 preserve the one-step rounding error.
    errors = []
    for H in range(51, 94):
        R = 5*H//9
        require(R >= 28 and 5*50//9 < 28, "threshold")
        gain = contribution(R)+contribution(R-1)
        errors.append(3*(H-R)-8*gain)
        if H >= 58:
            require(5*(H+36)//9 == R+20, "period")
            for t in (R, R-1):
                lo, hi = degree_range(t)
                require(hi-lo+1 >= 3, "inactive lower clamp")
                require(degree_range(t+20) == (lo+5, hi+8), "floor period")
                require(contribution(t+20) == contribution(t)+3, "gain period")
    require((min(errors), max(errors)) == (53, 71), "all rounding errors")
    # There are O_r(log N) steps because H_new=R-108*r <= 5H/9.
    # Terminal N<=319*r+50. Telescoping gives
    # 0 <= 3*N-8*D <= 957*r+150 + (324*r+71)*number_of_steps.
    print("PASS: 53 <= 3*(H-R)-8*gain <= 71; D(N,r)/N tends to 3/8.")


def examples():
    sample = list(blocks(10000, 3))
    require([(R, count) for _, _, R, count in sample]
            == [(5023, 1499), (2610, 775), (1270, 373), (525, 150), (111, 25)],
            "five blocks")
    for start, end, R, count in sample:
        print(f"r=3: ({start},{end}] R={R}: +{count}")
    for N, r, expected in ((10000, 1, 3321), (10000, 2, 3054), (10000, 3, 2822),
                           (1007, 3, 0), (1008, 3, 2), (100000, 3, 36061),
                           (1000000, 3, 373053)):
        rows = list(blocks(N, r))
        count = density_bound(N, r)
        require(count == expected, ("total", N, r))
        require(0 <= 3*N-8*count <= 957*r+150+(324*r+71)*len(rows), "telescoping")
        print(f"D({N},{r}) = {count}")


if __name__ == "__main__":
    check_short_chains()
    residual_sign()
    check_all_ranges()
    density_certificate()
    examples()
