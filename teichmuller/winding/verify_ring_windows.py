"""Integer checks for ring-windows.md and ring-splits.md, Python 3.11+.

Only the scalar comparisons and the indicated finite combinatorics are
tested here. The analytic argument and the asymptotic bounds are proofs
in the companion notes, not predictions from these short words.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod

from verify_winding import PI, log_bounds, require


def scalars():
    lo, hi = PI.lo, PI.hi
    require(Q(3) < lo < hi < Q(22, 7), "pi")
    require(log_bounds(2).hi < lo/4 and 5*hi < 16, "endpoint slope and sine")
    require(2*(1-(hi/10)**2/2)**4 > 1, "endpoint Jensen bound")
    require(2*log_bounds(64).hi+2*(1+log_bounds(hi).hi) < 13, "M finite")
    require(2*(1+log_bounds(16).hi) < 8, "M asymptotic")
    base = 1-4/Q(22, 7)**2
    require(base**949*(64*Q(51, 2000))**1000 < 1, "density upper")
    c = Q(834626843, 10**9)  # independently enclosed by verify_ring_density.py
    factor = prod(Q(l*l, l*l-1) for l in range(2, 21) if l % 3)
    require(factor == Q(206926720, 129140163), "20 site product")
    require(lo**2*factor > (8*c)**8*Q(1, 500)**2, "split lower")


def check_pairs(signs, distances):
    k = len(signs)
    # An exact exponent vector per vertex for the product over B; ignore self.
    rows = [[0]*(k//2+1) for _ in signs]
    for i, row in enumerate(rows):
        for j, t in enumerate(signs):
            if t == 1 and j != i:
                row[distances[i-j]] += 1
    for d in range(k):
        q = [(x+signs[(i+d)%k])//2 for i, x in enumerate(signs)]
        require(sum(q) == 1 and q.count(1)*2-1 == k-q.count(0), "shift count")
        for i, value in enumerate(q):
            if value != 1:
                continue
            # Exponents in k * product_{j != i} d_{i-j}^q_j.
            exps = [0]+[2]*(k//2)
            for j, power in enumerate(q):
                if j != i:
                    exps[distances[i-j]] += power
            require(exps == [a+b for a, b in zip(rows[i], rows[(i+d)%k])],
                    ("pair residue", signs, i, d))


def check_splits(signs):
    k = len(signs)
    x = signs+signs
    starts = [i for i in range(k) if x[i] == x[i+1]]
    if any(x[i] == x[i+1] == x[i+2] for i in range(k)):
        return 0
    require(sum(x[i] != x[i+2] for i in range(k)) == 2*len(starts),
            "distance two")
    require(2*sum(x[i] == x[i+1] == -1 for i in range(k)) == len(starts)-1,
            "disjoint minority pairs")
    ends = starts[1:]+[starts[0]+k]
    splits = sum(j-i != 2 for i, j in zip(starts, ends))
    q = [sum(x[i:i+4])//2 for i in range(k)]
    require(sum(q) == 2 and max(map(abs, q)) <= 1, "four site charge")
    require(q.count(1) == splits+1 and q.count(-1) == splits-1, "split identity")
    for i, b in enumerate(q):
        if b == 1:
            loc = x[i:i+4].index(-1)
            require(loc in (1, 2) and x[i+(loc+2)%4] == 1, "distance-two witness")
    return 1


def main():
    scalars()
    print("PASS: smoothing estimates, 47.45% upper and 0.2% split lower constants.")
    total = eligible = 0
    for k in range(3, 16, 2):
        distances = [min(i, k-i) for i in range(k)]
        for a in combinations(range(k), k//2):
            signs = [1]*k
            for j in a:
                signs[j] = -1
            check_pairs(signs, distances)
            eligible += check_splits(signs)
            total += 1
    require(total == sum(comb(k, k//2) for k in range(3, 16, 2)), "coverage")
    print(f"PASS: every shift and pair exponent for {total} labeled words, "
          f"split identities for {eligible} without triples.")


if __name__ == "__main__":
    main()
