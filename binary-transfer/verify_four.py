"""Exact checks for four-variable approximation by sums of at most two-variable terms.

Run with the standard library: python -B verify_four.py
All certificates use integers or Fraction, including the printed decimal bounds.
No floating-point fit, numerical optimizer, random data or quadrature is used.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

AXES = tuple(range(4))
PAIRS = tuple(combinations(AXES, 2))
CORNERS = tuple(product((0, 1), repeat=4))
# Unnormalized: both distributions have mass 6.
PLUS = {x: {1: 1, 4: 2}[sum(x)] for x in CORNERS if sum(x) in (1, 4)}
MINUS = {x: {3: 1, 0: 2}[sum(x)] for x in CORNERS if sum(x) in (0, 3)}


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def candidate(read):
    """read(k,*ids) = f(s + k*A + sum(u[i] for i in ids)), exactly."""
    def first(i, k):
        return read(k, i) - read(k)

    def second(i, j, k):
        return read(k, i, j) - read(k, i) - read(k, j) + read(k)

    base = read(0)
    singles = [(2*first(i, 0) + first(i, 1) + first(i, 2) - first(i, 3))/3
               for i in AXES]
    doubles = {(i, j): sum(second(i, j, k) for k in range(3))/3
               for i, j in PAIRS}
    lower = base + sum(singles) + sum(doubles.values())
    parts = [base/6 + (singles[i]+singles[j])/3 + doubles[i, j] for i, j in PAIRS]
    error = (-base + 2*read(1) - 2*read(3) + read(4))/6
    return read(0, *AXES), lower, error, parts


def project(weights, ids):
    counts = Counter()
    for x, mass in weights.items():
        counts[tuple(x[i] for i in ids)] += mass
    return counts


def mean(weights, values):
    return sum(mass * values[x] for x, mass in weights.items())/6


def verify_corners():
    # Testing all five basis vectors proves linear identities for arbitrary f_0,...,f_4.
    require(sum(PLUS.values()) == sum(MINUS.values()) == 6, "probability masses")
    target = {(0, 0): 2, (0, 1): 1, (1, 0): 1, (1, 1): 2}
    for pair in PAIRS:
        require(project(PLUS, pair) == project(MINUS, pair) == target, ("pair", pair))
    for i in AXES:
        require(project(PLUS, (i,)) == project(MINUS, (i,)) == {(0,): 3, (1,): 3},
                ("one-coordinate marginal", i))
    require(project(PLUS, AXES[:3]) != project(MINUS, AXES[:3]), "order-three control")

    for j in range(5):
        f = [Q(k == j) for k in range(5)]
        a = f[3]-3*f[2]+3*f[1]-f[0]
        b = f[4]-3*f[3]+3*f[2]-f[1]
        truth, approx = {}, {}
        for bits in CORNERS:
            def read(k, *ids):
                return f[k+sum(bits[i] for i in ids)]

            value, lower, error, parts = candidate(read)
            truth[bits], approx[bits] = value, lower
            require(6*error == a+b, ("error functional", j))
            residual = (0, (a+b)/3, b/3, 0, (a+b)/3)[sum(bits)]
            require(value-lower == residual, ("residual", j, bits))
            require(sum(parts) == lower, ("decomposition", j, bits))
            # Nine times the nonconstant part of a single pair block.
            pair_cost = (0, 2*(f[1]-f[0])+f[3]-f[1]-(f[4]-f[3]),
                         f[3]+f[4]-f[0]-f[1])
            for pair, part in zip(PAIRS, parts):
                require(9*(part-f[0]/6) == pair_cost[sum(bits[i] for i in pair)],
                        ("pair block", j, bits, pair))
            if bits in PLUS or bits in MINUS:
                sign = 1 if bits in PLUS else -1
                require(value-(lower+error) == sign*error, ("alternation", bits))
        require(mean(PLUS, truth)-mean(MINUS, truth) == 2*error, ("dual gap", j))
        require(mean(PLUS, approx) == mean(MINUS, approx), ("dual annihilation", j))
    print("PASS: 16 corners x 5 rational basis vectors; all 6 pair marginals (2,1,1,2)/6")
    print("      a=Delta^3 f0, b=Delta^3 f1; 6E=a+b; 3*(F-B_-) by K: 0,a+b,b,0,a+b")


def verify_layers():
    # z=exp(-lambda*A), eta=1-z, y_i=(1-exp(-lambda*u_i))/eta.
    # After removing the constant f(s) and the positive factor exp(-lambda*s),
    # each expression below is multiaffine in y and has degree <=4 in z.
    # Thus the 16 corners and five distinct rational z's prove polynomial
    # identities. The remaining interior evaluations are independent checks.
    nodes = (Q(0), Q(1, 13), Q(1, 2), Q(6, 7), Q(1))
    total = 0
    for z in nodes:
        eta = 1-z
        e = eta**3*(2-eta)/6
        by_weight = (0, 2*e, e-eta**4/6, 0, 2*e)
        # The two nontrivial inequalities reduce to products >=0 on 0<=z<=1.
        require(by_weight[2] == eta**3*z/3 and 2*e-by_weight[2] == eta**3/3,
                ("nonnegative factors", z))
        for y in product((Q(0), Q(1, 3), Q(1)), repeat=4):
            def read(k, *ids):
                return 1-z**k * prod(1-eta*y[i] for i in ids)

            value, lower, error, parts = candidate(read)
            interpolated = sum(by_weight[sum(bits)] *
                               prod(t if bit else 1-t for bit, t in zip(bits, y))
                               for bits in CORNERS)
            require(error == e and value-lower == interpolated, ("layer", z, y))
            require(0 <= value-lower <= 2*e and abs(value-lower-e) <= e,
                    ("one- and two-sided errors", z, y))
            require(min(parts) >= 0, ("negative pair block", z, y))
            total += 1
    print(f"PASS: {total} exact exponential-layer checks, including eta=0,1")

def hole_projections(weights, m):
    # Coordinate label bit*m + j means microinterval j in the low/high block.
    # The labels keep all corner and microcell positions, not just total areas.
    require(m > 0 and m % 2 == 0, "m must be a positive even integer")
    tables = {pair: Counter() for pair in PAIRS}
    size = 0
    for bits, mass in weights.items():
        block_size = 0
        for cell in product(range(m), repeat=4):
            if mass == 1 and sum(cell) % 2:
                continue
            point = tuple(m*bit+j for bit, j in zip(bits, cell))
            for (i, j), table in tables.items():
                table[point[i], point[j]] += 1
            block_size += 1
        require(2*block_size == mass*m**4, ("corner occupancy", bits, block_size))
        size += block_size
    require(size == 3*m**4, ("hole volume", size))
    return tables


def verify_holes(m):
    plus = hole_projections(PLUS, m)
    minus = hole_projections(MINUS, m)
    for pair in PAIRS:
        require(plus[pair] == minus[pair], ("hole projection", m, pair))
        for i, j in product(range(2*m), repeat=2):
            # For equal corner bits: total weight 2; otherwise: weight 1.
            wanted = m*m if i//m == j//m else m*m//2
            require(plus[pair][i, j] == wanted, ("projected cell", m, pair, i, j))
    print(f"PASS: m={m}; {3*m**4} holes per domain; {6*4*m*m} paired counts")


def root_floor(x, degree):
    """Greatest nonnegative integer k with k**degree <= x, for rational x>=0."""
    lo, hi = 0, 1
    while hi**degree <= x:
        hi *= 2
    while lo+1 < hi:
        mid = (lo+hi)//2
        if mid**degree <= x:
            lo = mid
        else:
            hi = mid
    require(lo**degree <= x < (lo+1)**degree, "root enclosure")
    return lo


def error_bounds(s, A, alpha, digits=28):
    """Enclose E for rational s,A>=0, alpha in (0,1), with outward rounding."""
    s, A, alpha = Q(s), Q(A), Q(alpha)
    require(s >= 0 and A >= 0 and 0 < alpha < 1, "invalid power parameters")
    scale = 10**digits
    lo = hi = 0
    for j, coefficient in enumerate((-1, 2, 0, -2, 1)):
        base = (s+j*A)**alpha.numerator * scale**alpha.denominator
        left = root_floor(base, alpha.denominator)
        right = left + int(left**alpha.denominator != base)
        lo += min(coefficient*left, coefficient*right)
        hi += max(coefficient*left, coefficient*right)
    return Q(lo, 6*scale), Q(hi, 6*scale)


def display(interval, digits=16):
    """Decimal interval with rational, directed endpoint rounding."""
    scale = 10**digits
    lo, hi = interval
    left, right = lo*scale//1, -((-hi*scale)//1)
    require(Q(left, scale) <= lo <= hi <= Q(right, scale), "decimal rounding")

    def fixed(n):
        sign = "-" if n < 0 else ""
        return f"{sign}{abs(n)//scale}.{abs(n)%scale:0{digits}d}"

    return f"[{fixed(left)}, {fixed(right)}]"


def verify_constants():
    require(error_bounds(1, 0, Q(1, 2)) == (0, 0), "degenerate amplitude")
    for s in (0, 1):
        for p in (2, 3, 5):
            lo, hi = error_bounds(s, 1, Q(1, p))
            require(0 < lo <= hi and hi-lo <= Q(1, 10**28), "constant enclosure")
            print(f"s={s}, A=1, alpha=1/{p}: E {display((lo, hi))}; "
                  f"2E {display((2*lo, 2*hi))}")

    # In u-space put low/high blocks at [r,2r] and [1-2r,1-r].
    # For s=0, A=1, alpha=1/2, |F(u)-F(corner)| <= sqrt(8r).
    # Both holes have volume 3*r**4 and the same two-coordinate pushforwards.
    r = Q(1, 32768)
    radius = Q(1, 64)
    lo, hi = error_bounds(0, 1, Q(1, 2))
    require(radius**2 == 8*r and 2*lo > Q(1, 6), "corner gap and radius")
    require(2*lo-2*radius > Q(1, 8), "finite grid gap")
    print("PASS: inner blocks of side 1/32768, alpha=1/2, s=0, A=1: "
          "normalized hole mean gap > 1/8")


def main():
    verify_corners()
    verify_layers()
    for m in (2, 4, 6, 8):
        verify_holes(m)
    verify_constants()
    print("PASS: all four-variable certificates")


if __name__ == "__main__":
    main()
