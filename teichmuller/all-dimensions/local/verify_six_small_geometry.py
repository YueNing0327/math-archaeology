"""Certified geometric costs for t >= 0 in six-small-geometry.md.

geo(n, R, band) returns a strict rational upper bound without rerunning the
certificate.  Run the module to verify all bounds and near-extremal witnesses.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product

from verify_six_normal import C, I, SCALE, exponential, interval, log_bounds, negative_price, require

M, D, K = Q("1.0472"), Q(".157"), Q(".52")
F = 1 + M
S_MAX = Q("1.8502")
SIGMA = log_bounds(interval(F))
BANDS = (Q(0), Q(".12"), Q(".31"), Q(".6932"))
# Rows: n, 2R, band, upper bound in thousandths; witness u,y,t.
# For the last band the witness .693147 lies strictly below log(2).
ROWS = """
0 0 0 1459 .12 0 0
0 0 1 1848 .31 0 0
0 0 2 2632 .693147 0 0
0 1 1 2459 .12 0 0
0 1 2 2469 .693147 0 0
0 2 1 3459 .12 0 0
0 2 2 2709 .31 0 0
0 3 1 4900 .12 0 1.405
0 3 2 3580 .31 0 1.405
0 4 1 7005 .12 0 2.773
0 4 2 5115 .31 0 2.773
1 0 0 1656 .12 .28 0
1 0 1 2156 .31 .305 0
1 0 2 3163 .693147 .294 0
1 1 1 2656 .12 .28 0
1 1 2 3015 .693147 .353 .186
1 2 1 3747 .12 .38926 .386
1 2 2 3145 .31 .44 .472
1 3 1 5077 .12 .390 1.009
1 3 2 3917 .31 .522 .938
1 4 1 7013 .12 .0854 2.667
1 4 2 5189 .31 .239 2.461
9 0 0 3735 .12 .38926 .337
9 0 1 5399 .31 .421 .421
9 0 2 8986 .693147 .493 .609
9 1 1 6055 .31 .444 .481
9 1 2 9141 .693147 .512 .664
9 2 1 6742 .31 .465 .541
9 2 2 9323 .693147 .530 .718
9 3 1 7457 .31 .487 .599
9 3 2 9532 .693147 .548 .771
9 4 1 8608 .12 .450 .562
9 4 2 9768 .693147 .566 .824
"""
TABLE = {(int(n), Q(int(twice), 2), int(b)): (Q(int(up), 1000), tuple(map(Q, (x, y, t))))
         for n, twice, b, up, x, y, t in map(str.split, ROWS.strip().splitlines())}


def geo(n: int, R: Q, band: int) -> Q:
    return TABLE[n, Q(R), band][0]


@lru_cache(None)
def decay(y):
    return exponential(interval(-y))


@lru_cache(None)
def neg_cost(t):
    return negative_price(interval(t))[0]


@lru_cache(None)
def log_charge(u):
    return log_bounds(interval(u)) + u if u else interval(0)


def price(x):
    # All pieces meeting the argument are enclosed, including either side
    # of 0 and log F.  The negative part reuses the actual joined price.
    if x.hi <= 0:
        return -negative_price(-x)[0]
    pos = I(max(0, x.lo), x.hi)
    terms = []
    if pos.lo <= SIGMA.hi:
        terms.append(exponential(pos)-1-pos)
    if pos.hi >= SIGMA.lo:
        terms.append(M*pos+M-F*SIGMA)
    if x.lo < 0:
        terms.append(-negative_price(I(0, -x.lo))[0])
    return I(min(v.lo for v in terms), max(v.hi for v in terms))


@lru_cache(None)
def geometry(u, y):
    s = 1+D+u
    r = decay(y)
    v = 1+r*(D+u)
    T = y+s-v
    lines = (interval(0), M-K*T, M-Q(".067")-Q(".38")*T)
    return T, tuple(s*M-y-r*v*h for h in lines)


@lru_cache(None)
def factors(u, y, t):
    T, lines = geometry(u, y)
    b = neg_cost(t)
    p = price(T-t)
    return (1+D+u)*M+u-t-b, tuple(d-b-p for d in lines), t-log_charge(u)


def witness(n, R, band):
    bound, (u, y, t) = TABLE[n, R, band]
    require((C-u).lo > 0 and BANDS[band] <= u <= BANDS[band+1] and y >= 0 and t >= 0,
            "witness domain")
    base, facets, extra = factors(u, y, t)
    lower = min((base+n*r+R*extra).lo for r in facets)
    require(lower > interval(bound-Q(".003")).hi, f"loose witness: {(n,R,band)}")
    return lower


def certify(n, R, band, refine):
    threshold = interval(geo(n, R, band)).lo
    witness(n, R, band)
    # The maximum over the whole box is <= min over three smooth prices
    # of (maximum among its corners plus the sum of chord errors).
    curvature = (n*F, 18*n, (1+n)*K+n*F)
    stack = [(((BANDS[band], BANDS[band+1]), (Q(0), Q(2 if n else 0)),
               (Q(0), Q("2.8"))), 0, refine)]
    leaves = depth_max = 0
    while stack:
        intervals, depth, extra = stack.pop()
        errors = [k*(b-a)**2 for k, (a,b) in zip(curvature, intervals)]
        toll = interval(sum(errors)/8).hi
        cost = [-(10**4)*SCALE]*3
        for u,y,t in product(*intervals):
            intercept, slopes, multiplier = factors(u, y, t)
            common = intercept.hi + (R*multiplier).hi
            for j,slope in enumerate(slopes):
                cost[j] = max(cost[j], common+n*slope.hi)
        good = min(cost)+toll < threshold
        if good and not extra:
            leaves += 1
            depth_max = max(depth_max, depth)
            continue
        require(depth < 72, f"uncertified: {(n,R,band)} {intervals}")
        axis = errors.index(max(errors))
        a,b = intervals[axis]
        m = (a+b)/2
        for half in ((a,m),(m,b)):
            parts = list(intervals)
            parts[axis] = half
            stack.append((tuple(parts), depth+1, extra-int(good)))
    return leaves, depth_max


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=[0,1,2], default=0)
    refine = parser.parse_args().refine
    require((C-Q(".693147")).lo > 0 and (Q(".6932")-C).lo > 0, "log two")
    require(4*C.hi < interval("2.8").lo and S_MAX*M < 2, "tails")
    require((2+(S_MAX-1)*(1-decay(Q(2)))).hi < interval("2.8").lo, "T on y<=2")
    require(S_MAX == 1+D+BANDS[-1], "range")
    v = S_MAX
    require((4*v-3)*M+2*(2*v-1)*K*v+v*K*(v-1)+F*v*v < 18, "y curvature")
    require({(n, Q(j,2), b) for n in (0,1,9) for b in range(3)
             for j in range(5 if b else 1)} == TABLE.keys(), "table coverage")
    total = 0
    for n,R,band in TABLE:
        if n:
            require(geo(n,R,band) >= geo(0,R,band), "large y")
        leaves, depth = certify(n, R, band, refine)
        total += leaves
        print(f"n={n} R={R} band={band} < {geo(n,R,band)}: {leaves} boxes depth {depth}")
    print("PASS: 33 strict bounds, witness gaps < .003; closed boxes", total)


if __name__ == "__main__":
    main()
