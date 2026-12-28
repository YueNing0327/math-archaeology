"""Directed comparisons of specific odd-ring trial families, not global search.

Run python -B verify_ring_trials.py in this directory (Python 3.11+, stdlib).
Uses verify_ring.py and verify_winding.py for directed log-chord enclosures.
"""
from fractions import Fraction as Q

from verify_ring import costs, defects, enclose, product_score
from verify_winding import log_bounds, require, show


def from_gaps(k, gaps):
    """Start a 00 edge at 0; close with the remaining odd gap."""
    starts = {0}
    last = 0
    for gap in gaps:
        last += gap
        starts.add(last)
    require(last < k and len(gaps) % 2 == 0, "gap list")
    word = ["0"]
    for i in range(k-1):
        word.append(word[-1] if i in starts else str(1-int(word[-1])))
    actual = {i for i in range(k) if word[i] == word[(i+1) % k]}
    require(starts == actual and word.count("1") == k//2, "closing edge or mass")
    return "".join(word)


def packed(k, h):
    word = from_gaps(k, [2]*(2*h))
    require(word == "0011"*h+"0"+"01"*(k//2-2*h), "packed form")
    return word


def split(k, h, position, extra):
    require(1 <= position <= h and extra > 0 and 4*(h+extra) < k, "split")
    gaps = [2]*(2*h)
    gaps[position-1] += 2*extra
    gaps[-position] += 2*extra
    return from_gaps(k, gaps)


def quadratic(k, centered):
    m, b = k//2, (k//2) % 2

    def rounded(j):
        num = 4*j*(j-b)+2*k
        if centered:
            num -= m+b-2*j
        return num//(4*k)

    word = ["0"]
    for j in range(1, m+1):
        change = rounded(j)-rounded(j-1)
        require(change in (0, 1), "quadratic step")
        word.append("01" if change else "10")
    return "".join(word)


def scores(k, weights, width, words):
    """Reuse integer potentials; only the changed letters need updating."""
    table = [weights[-j:]+weights[:-j] for j in range(k)]
    previous = "0"*k
    field = [0]*k
    results = []
    for label, word in words:
        require(len(word) == k and word.count("1") == k//2, (label, "mass"))
        for j, bit in enumerate(word):
            if previous[j] == bit:
                continue
            if bit == "1":
                field = [a+b for a, b in zip(field, table[j])]
            else:
                field = [a-b for a, b in zip(field, table[j])]
        previous = word
        hi = max(x for x, bit in zip(field, word) if bit == "1")
        lo = min(x for x, bit in zip(field, word) if bit == "0")
        results.append((label, word, enclose(hi-lo, k//2, width)))
    return results


def best(trials):
    return min(trials, key=lambda row: row[2].hi)


def require_gap(k, leader, others):
    """Use the finite t>=8k comparison threshold for every discarded word."""
    for label, word, interval in others:
        if word in leader[1]+leader[1]:
            continue
        gap = interval.lo-leader[2].hi
        require(gap > Q(1, 100*k*k), (k, leader[0], label, "unresolved gap"))


def check_ratio(k, row, lower):
    """Certify D_A D_B/k^2 in an interval of width 10^-7."""
    hi = Q(lower)+Q(1, 10**7)
    require(-log_bounds(k*hi).lo < row[2].lo and
            row[2].hi < -log_bounds(k*Q(lower)).hi, "normalized product")


def check(k):
    weights, width, lengths = costs(k)
    limit = k//4
    blocks = scores(k, weights, width,
                    ((h, packed(k, h)) for h in range(limit+1)))
    references = scores(k, weights, width,
                        ((name, quadratic(k, name == "centered"))
                         for name in ("plain", "centered")))
    if k <= 67:
        shapes = ((h, a, d) for h in range(1, limit)
                  for a in range(1, h+1) for d in range(1, limit-h+1))
    else:
        shapes = ((h, 2, 1) for h in range(2, limit))
    splits = scores(k, weights, width,
                    (((h, a, d), split(k, h, a, d)) for h, a, d in shapes))
    compact = best(blocks)
    if k < 67:
        require_gap(k, compact, blocks+references+splits)
    elif k <= 265:
        witness = best(splits)
        require_gap(k, witness, blocks+references)
        if k == 67:
            require(compact[0] == 4 and witness[0] == (3, 2, 1), "k=67 shapes")
            require_gap(k, compact, blocks)
            require_gap(k, witness, splits)
            for row, lower in zip([compact, witness]+references,
                                  (".0778705", ".0780848", ".0648604", ".0690885")):
                independent = product_score(row[1], lengths)
                require(independent.lo <= row[2].hi and row[2].lo <= independent.hi,
                        ("independent chord products", row[0]))
                check_ratio(k, row, lower)
                print(f"67: {row[0]}, F={defects(row[1])}, score {show(row[2], 16)}")
            gap = compact[2]-witness[2]
            require(gap.lo > Q("0.00274812"), "k=67 strict margin")
            print("67: packed minus split score", show(gap, 16))
        if k in (75, 101, 135, 201, 257, 265):
            print(f"{k}: split {witness[0]} wins over all packed words and both references")
    else:
        require_gap(k, references[1], blocks+splits)
        print(f"{k}: centered rounding wins over packed and the second-gap split family")
    return len(blocks), len(splits)


def main():
    # k >= 12^4+1: h=floor((k/8)^.25)>=7, a=2h+1<=2*k^.25.
    start = 12**4+1
    require(start > 8*7**4 and
            Q(2, start-1)+Q(6, 12**3)+Q(14, 45)+Q(1, 100*start**2) < Q(1, 3),
            "reference product > k^2/24")
    require(Q(3, 2)/(4*15**2) < Q(1, 24**2), "eventual split bound")
    total_packed = total_split = 0
    for k in range(3, 266, 2):
        pairs, shapes = check(k)
        if k <= 67:
            total_packed += pairs
            total_split += shapes
    for k in (267, 513):
        check(k)
    print(f"3..67 odd: {total_packed} packed, {total_split} symmetric splits, "
          "66 quadratic trials (counting repetitions).")
    print("PASS: restricted-family comparisons, not a global enumeration.")


if __name__ == "__main__":
    main()
