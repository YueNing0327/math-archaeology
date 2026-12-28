"""Balanced two-gap certificate, ordinary Python integers and fractions only.

A weight W means degree W-2 after the factor AB has been divided out.
The result is checked on the entire cone, not inferred from sampled points.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, prod

import verify_ring_edge_depth_finite as cuts
import verify_ring_edge_span as span


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


KAPPA = {2: Q(27, 2), 3: Q(81), 4: Q(729, 2)}
SCALES = {2: 18, 3: 16, 4: 288}
POINTS = (
    (-1, -4, -2, -2), (2, 6, 3, 4), (1, 6, 2, 3), (2, -5, 1, -10),
    (1, 6, -2, -3), (2, 6, 2, 6), (1, 6, -1, -6), (0, 6, 0, 3),
)
AT_SPECIAL_POINT = {2: -7200, 3: -705600, 4: -51861600}


def times(*polynomials):
    # Sparse monomials are S^i P^j R^k, P=-(C+D), R=CD. Their weights are 1,1,2.
    out = {(0, 0, 0): 1}
    for poly in polynomials:
        result = Counter()
        for (i, j, k), u in out.items():
            for (l, m, n), v in poly.items():
                result[i+l, j+m, k+n] += u*v
        out = {a:b for a,b in result.items() if b}
    return out


def target(h, depth):
    # With lambda_3=(S-P)/3 and mu_3=(2S+P)/3, the two invariants
    # satisfy 3Q=S^2+SP+P^2-3R and J=lambda_3^3-mu_3^3-Q(lambda_3-mu_3).
    three_q = {(2, 0, 0): 1, (1, 1, 0): 1, (0, 2, 0): 1, (0, 0, 1): -3}
    twenty_seven_j = times(
        {(1, 0, 0): -1, (0, 1, 0): -2},
        {(2, 0, 0): 4, (1, 1, 0): -2, (0, 2, 0): -2, (0, 0, 1): 9})
    factor = KAPPA[h]*(-3)**(depth-2)/(27*3**(h-2))
    return times({(depth-1, 0, depth-1): factor}, twenty_seven_j,
                 *([three_q]*(h-2)))


def multiply(x, y):
    out = [0]*(len(x)+len(y)-1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            out[i+j] += a*b
    return tuple(out)


@lru_cache(None)
def prefix_product(powers):
    # The factor of index m is [z^m] 1/(1-Pz+Rz^2). All products are
    # homogeneous, so store only the R exponent, with the P exponent implicit.
    if not powers:
        return (1,)
    n = powers[-1]
    return multiply(prefix_product(powers[:-1]),
                    [(-1)**j*comb(n-j, j) for j in range(n//2+1)])


def polynomial(table, w, scale, depth):
    # Chronological blocks. For the last block k use power k-2;
    # for every earlier block k use k-1 and include one -S.
    seen = 0
    totals = Counter()
    for index in range(1 << (w-1), 1 << w, 2):
        seen += 1
        c = table[index]
        if not c:
            continue
        exps = [len(t) for t in format(index, "b").split("1")[1:]]
        exps[-1] -= 1
        i = len(exps)-1
        require(i+1 >= depth and min(exps) >= 0, ("word", index))
        for k, value in enumerate(prefix_product(tuple(sorted(exps)))):
            totals[i, w-2-i-2*k, k] += (-1)**i*c*value
    require(seen == 2**(w-2), ("count", w))
    return {m: Q(v, scale) for m,v in totals.items() if v}


def point_check(poly, h, depth, point):
    a,b,c,d = point
    require(a*b == c*d, point)
    s,p,r = a+b+c+d, -c-d, c*d
    lam = (Q(a-2*b-c-d,3), Q(-2*a+b-c-d,3), Q(a+b+2*c+2*d,3))
    mu = (Q(-a-b+c-2*d,3), Q(-a-b-2*c+d,3), Q(2*a+2*b+c+d,3))
    q = sum(x*x for x in lam)/2
    j = prod(lam)-prod(mu)
    require(2*q == sum(x*x for x in mu) and prod(lam)+prod(mu) == r*s, point)
    value = sum(v*s**i*p**l*r**k for (i,l,k),v in poly.items())
    expected = KAPPA[h]*(-3)**(depth-2)*(r*s)**(depth-1)*j*q**(h-2)
    require(value == expected, ("point", h, depth, point, value, expected))
    if point == POINTS[0]:
        require(value == AT_SPECIAL_POINT[h]*108**(depth-2), ("special", h, depth))
    return value


def direct_seed(h, table):
    # All regularized words as well as admissible ones, by literal deletion.
    n, r = 2*h+4, 2*h+1
    for i, word in enumerate(product((0,1), repeat=n)):
        value = span.compose(word, (r,3))-span.compose(word, (3,r))
        require(value*SCALES[h] == table[i], ("seed orientation", h, i))


def lowest_layer(h, depth, table, w):
    # Independent comparison: two-point contractions of the cyclic deletion
    # polynomial at (0,x_1,...,x_depth), against the full finite cut table.
    u,v = 1,3

    @lru_cache(None)
    def evaluate(coords):
        if len(coords) == 2:
            return (coords[0]-coords[1])**(2*h)
        total = 0
        for i,t in enumerate(coords):
            right = coords[(i+1)%len(coords)]
            total += ((t-coords[i-1])**2-(right-t)**2)*evaluate(coords[:i]+coords[i+1:])
        return total

    read = 0
    for data in product((u,v), repeat=depth):
        f = evaluate((0,)+data)
        sign = (-1)**data.count(v)
        read += sign*prod(data[:-1])*f
    read = Q(read, (u-v)**depth)
    first = -Q(evaluate((0,u,v)), u-v)
    require(read == first*(3*u*v)**(depth-2), ("cyclic", h, depth))
    direct = 0
    for mask in range(1 << (w-1), 1 << w, 2):
        if mask.bit_count() == depth and table[mask]:
            seq = span.decode(tuple(map(int,format(mask,"b"))))
            direct += table[mask]*(u**(seq[0]-1)-v**(seq[0]-1))*prod(
                u**k-v**k for k in seq[1:])
    require(read == Q(direct, SCALES[h]*(u-v)**depth), ("lowest", h, depth))


def main():
    checked = 0
    for h in (2,3,4):
        table = cuts.small_bracket(2*h+1, 3)
        direct_seed(h, table)
        for depth in range(2, (19-2*h)//3+1):
            w = 3*depth+2*h-2
            if depth > 2:
                table = cuts.extend(table, w-3)
            actual = polynomial(table, w, SCALES[h], depth)
            require(actual == target(h, depth), ("polynomial", h, depth, actual))
            lowest_layer(h, depth, table, w)
            values = [point_check(actual, h, depth, point) for point in POINTS]
            print("PASS: h", h, "d", depth, "weight", w, "special value", values[0])
            checked += 1 << (w-2)
    print("PASS:", checked, "admissible words; symbolic cone and cyclic contraction.")


if __name__ == "__main__":
    main()
