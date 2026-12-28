"""Exact rank histograms at offsets 0..3, scalar entropy and normal scales.
Pure Python. See ring-edge-window.md.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import product
from math import comb, gcd, log, sqrt

from verify_ring_gap_marks import mobius


@cache
def groups(j):
    # (base depth, excess slots) for a positive-cost letter. A duplicate
    # represents two different letters. Common shifts are counted later.
    atoms = {1: [(2, 0), (5, 0)], 2: [(2, 0), (3, 0), (4, 0), (5, 1), (6, 1)],
             3: [(2, 0), (3, 0), (4, 0), (4, 0), (5, 1), (5, 1), (6, 1), (7, 1)]}
    out = Counter()
    for m in range(j+1):
        for costs in product(range(1, j+1), repeat=m):
            if sum(costs) == j:
                for choices in product(*(atoms[c] for c in costs)):
                    out[m, sum(p[0] for p in choices), sum(p[1] for p in choices)] += 1
    return out


def histogram(d, j):
    if d < 2 or not 0 <= j <= 3:
        raise ValueError("depth >= 2; offset in 0..3")
    totals = Counter()
    common = gcd(d, j)
    for e in range(1, common+1):
        if common % e:
            continue
        sign = mobius(e)
        if not sign:
            continue
        for length in range(1, d//(2*e)+1):
            for (m, depth, extra), multiplicity in groups(j//e).items():
                left = d//e-4*(length-m)-depth
                if length >= m and left >= 0:
                    totals[length*e, (length+extra)*e] += (
                        sign*multiplicity*comb(length, m)*comb(left+length-1, length-1))
    result = Counter()
    for (length, slots), total in totals.items():
        if total % length or total < 0:
            raise ArithmeticError((d, j, length, slots, total))
        if total:
            result[slots+1] += total//length
    return result


def scales():
    r = 0.725
    for _ in range(6):
        r -= (r+r**4-1)/(1+4*r**3)
    p = (1-r)/(4-3*r)
    sigma = sqrt(r*(1-r)/(4-3*r)**3)

    def h(x):
        return -x*log(x)-(1-x)*log(1-x)
    lo, hi = 0, 0.5
    for _ in range(70):
        x = (lo+hi)/2
        if h(x)+2*h(x/2) < -log(r):
            lo = x
        else:
            hi = x
    return p, sigma, lo


def report(d, j, show):
    row = histogram(d, j)
    total = sum(row.values())
    levels = [10, 50, 90, 100]
    reached = {}
    observed = 0
    if show:
        print("sites     increase     total visible     fraction")
    for i in sorted(row):
        observed += row[i]
        if show:
            print(i, row[i], observed, f"{observed/total:.6f}")
        for q in levels:
            if 100*observed >= total*q:
                reached.setdefault(q, i)
    print("depth", d, "offset", j, "weight", 3*d+2*j, "dimension",
          total if total.bit_length() < 500 else f"{total.bit_length()} bits",
          "thresholds", reached)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=15)
    parser.add_argument("--offset", type=int, default=2)
    parser.add_argument("--summary", action="store_true")
    opt = parser.parse_args()
    if histogram(15, 2) != {2: 3, 3: 47, 4: 128, 5: 47}:
        raise ArithmeticError("weight 49")
    if sum(histogram(100, 0).values()) != 992299992910:
        raise ArithmeticError("weight 300")
    print("rank center, width coefficient, general lower threshold:", scales())
    report(opt.depth, opt.offset, not opt.summary)
