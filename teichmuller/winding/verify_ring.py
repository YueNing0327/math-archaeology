"""Odd regular polygons, half-turn target, d=epsilon**(1/3).

Python 3.11+, standard library. Keep verify_winding.py alongside this file.
  python -B verify_ring.py             # every odd k from 3 through 27
  python -B verify_ring.py --limit 29  # exponential running time

For k=2m+1 fix the orientation with m ones. With p_i=word_i-1/2,
the cluster.md formula gives W_i=(2p_i/3-1/6)L + log(k)/2 + F_i.
Thus E = L/3 + score/2 + o(1), and SMALLER score wins, where
    F_i = -sum_{j in ones, j != i} log D_{|i-j|}, D_j = 2 sin(pi*j/k),
    score = max_{i in ones} F_i - min_{i in zeros} F_i.
The reported gaps are for score (twice the error's constant-term gap).
An all-equal sign, a period spread >=2, or |sum p_i|>=3/2 cannot tie
the leading coefficient 1/3. The certificates are for the ideal scores,
not finite-epsilon estimates. There is no floating-point arithmetic.
"""
from argparse import ArgumentParser
from bisect import insort
from fractions import Fraction as Q
from math import comb
from verify_winding import PI, Interval, ceiling, log_bounds, require, show


UNIT = 10**28


def chord(k, d):
    """2 sin(pi*d/k) by directed rational alternation, 0 < x < 2."""
    scale = 10**40
    x = PI*d/k
    require(0 < x.lo <= x.hi < 2, "sine range")
    a = (scale*x.lo)//1
    b = ceiling(scale*x.hi)
    low2, high2 = a*a//scale, -(-b*b//scale)
    lo = hi = 0
    for j in range(24):
        if j % 2:
            lo, hi = lo-b, hi-a
        else:
            lo, hi = lo+a, hi+b
        den = scale*(2*j+2)*(2*j+3)
        a = a*low2//den
        b = -(-b*high2//den)
    # Each magnitude ratio is <= 4/6. The next term is positive.
    require(0 < lo <= hi+b, "positive chord")
    return Interval(Q(2*lo, scale), Q(2*(hi+b), scale))


def costs(k):
    short = [chord(k, d) for d in range(1, k//2+1)]
    lengths = [Interval(Q(1), Q(1))]+short+short[::-1]
    weights = []
    width = 0
    for length in lengths:
        lo = -log_bounds(length.hi).hi
        hi = -log_bounds(length.lo).lo
        low = (UNIT*lo)//1
        high = ceiling(UNIT*hi)
        weights.append(low)
        width = max(width, high-low)
    require(weights[0] == 0 and 0 < width <= 2, "chord log precision")
    total = -log_bounds(k)
    require(sum(weights) <= UNIT*total.hi and
            UNIT*total.lo <= sum(weights)+(k-1)*width, "product of all chords = k")
    return weights, width, lengths


def necklaces(k, m):
    """Generate least rotations with m ones, low bit first.

    Prefixes repeat a block strictly smaller than its proper suffixes.
    Repeating the next block bit preserves this invariant. Raising a zero
    to one makes the entire new prefix strictly smaller than every proper
    suffix: before raising, no equal-length suffix was smaller than the
    matching prefix (compare rotations of the repeated block), and the
    raised last bit belongs to every suffix but not its matching prefix.
    A leaf with period k is therefore a unique least rotation. Different
    branches differ at a bit. Since gcd(k,m)=1, all orbits have size k;
    the independent binomial count below certifies completeness.
    """
    # The first bit is zero. At position i repeat the bit i-period,
    # or increase it from zero to one and start a longer period.
    def extend(i, period, left, word):
        if not left:
            # A tail of zeroes cannot be a nonconstant least rotation.
            if i == k and period == k:
                yield word
            return
        if i+left > k:
            return
        if (word >> (i-period)) & 1:
            yield from extend(i+1, period, left-1, word | (1 << i))
        else:
            if i+left < k:
                yield from extend(i+1, period, left, word)
            yield from extend(i+1, i+1, left-1, word | (1 << i))
    yield from extend(1, 1, m, 0)


def sums(weights):
    table = [0]
    for weight in weights:
        table += [x+weight for x in table]
    return table


def evaluate(mask, k, m, low, high, best=None):
    left = (1 << m)-1
    tail = 1 << (k-1)
    lo = hi = None
    for _ in range(k):
        value = low[mask & left]+high[mask >> m]
        if mask & 1:
            if hi is None or value > hi:
                hi = value
            mask = (mask >> 1) | tail
        else:
            if lo is None or value < lo:
                lo = value
            mask >>= 1
        if best is not None and hi is not None and lo is not None and hi-lo > best:
            return None
    return hi-lo


def as_word(mask, k):
    return format(mask, f"0{k}b")[::-1]


def enclose(value, m, width):
    # Every included log is underestimated by between 0 and width/UNIT.
    # On 1 there are m-1 terms; on 0 there are m. Taking extrema preserves
    # these one-sided errors, including in the presence of exact ties.
    return Interval(Q(value-m*width, UNIT), Q(value+(m-1)*width, UNIT))


def top_three(k, weights, width):
    """Enumerate all rotation classes, keeping the lowest integer scores."""
    m = k//2
    low, high = sums(weights[:m]), sums(weights[m:])
    count, top = 0, []
    for mask in necklaces(k, m):
        count += 1
        # Partial max-min can only increase. The third-best complete
        # integer score can only decrease. No possible leader is pruned.
        ceiling_score = top[2][0] if len(top) == 3 else None
        value = evaluate(mask, k, m, low, high, ceiling_score)
        if value is not None:
            insort(top, (value, mask))
            del top[3:]
    require(count*k == comb(k, m) and len(top) == min(3, count),
            ("incomplete rotation cover", k, count))
    best = [(as_word(mask, k), enclose(value, m, width)) for value, mask in top]
    # Every other class has lower endpoint at least that of third place.
    # Do not silently assume a tied word is a reflection of the winner.
    for (_, before), (_, after) in zip(best, best[1:]):
        require(before.hi < after.lo, ("leader intervals overlap", k, best))
    return count, best


def product_score(word, lengths):
    """Independent check, no bit rotations, weight tables or pruning.

    For P_i = product of distances to ones, skipping i itself, the score
    is log(max_{zeros} P_i / min_{ones} P_i). Slot zero is the factor 1.
    """
    ones = [j for j, bit in enumerate(word) if bit == "1"]
    products = {"0": [], "1": []}
    for i, bit in enumerate(word):
        lo = hi = Q(1)
        for j in ones:
            length = lengths[abs(i-j)]
            lo *= length.lo
            hi *= length.hi
        products[bit].append((lo, hi))
    lo = max(a for a, _ in products["0"])/min(b for _, b in products["1"])
    hi = max(b for _, b in products["0"])/min(a for a, _ in products["1"])
    return Interval(log_bounds(lo).lo, log_bounds(hi).hi)


def exact_powers(word, weights, width):
    """Certify the chord exponents of exp(score) for the 11/13 comparison."""
    k = len(word)
    rows = {"0": set(), "1": set()}
    for i, bit in enumerate(word):
        counts = [0]*(k//2)
        for j, other in enumerate(word):
            if other == "1" and i != j:
                distance = abs(i-j)
                counts[min(distance, k-distance)-1] += 1
        value = sum(a*b for a, b in zip(counts, weights[1:]))
        rows[bit].add((value, tuple(counts)))
    # Equal counts are identical products. Distinct counts that might
    # attain the same extremum must be resolved before claiming a formula.
    zero, one = min(rows["0"]), max(rows["1"])
    require(all(v-zero[0] > k*width for v, _ in rows["0"]-{zero}) and
            all(one[0]-v > k*width for v, _ in rows["1"]-{one}),
            ("unresolved extremal product", word))
    return tuple(a-b for a, b in zip(zero[1], one[1]))


def defects(word):
    return sum(a == b for a, b in zip(word, word[1:]+word[:1]))


def verify(k):
    require(k >= 3 and k % 2 == 1, "odd k >= 3 required")
    weights, width, lengths = costs(k)
    count, best = top_three(k, weights, width)
    word, score = best[0]
    for name, interval in best[:2]:
        other = product_score(name, lengths)
        require(other.lo <= interval.hi and interval.lo <= other.hi,
                ("independent product score", k, name))
    print(f"k={k}, rotation classes={count}, words={k*count}, defects={defects(word)}")
    print("  best  ", word, show(score, 18))
    if count > 1:
        second, runner = best[1]
        gap = runner-score
        require(gap.lo > 0, ("no strict separation", k))
        print("  second", second, show(runner, 18))
        print("  gap   ", show(gap, 18))
    # Two independently specified trial families, never used by top_three.
    # v1 is the single defect, v3 replaces the final 0101 by 0011.
    if k >= 7:
        m = k//2
        v1 = "0"+"01"*m
        v3 = "0"+"01"*(m-2)+"0011"
        comparison = product_score(v1, lengths)-product_score(v3, lengths)
        require(comparison.lo > 0 or comparison.hi < 0, ("ambiguous v1/v3", k))
        print("  score(v1)-score(v3)", show(comparison, 18))
        if k in (11, 13):
            a = exact_powers(v1, weights, width)
            b = exact_powers(v3, weights, width)
            difference = tuple(x-y for x, y in zip(a, b))
            require(difference == (1, -2, 0, 0, 1)+(0,)*(m-5),
                    ("chord simplification", k, difference))
            print("  exp(score(v1)-score(v3)) = D1*D5/D2^2")
    return count, defects(word)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=27, help="last odd k to include")
    args = parser.parse_args()
    if args.limit < 3 or args.limit % 2 == 0:
        parser.error("--limit must be odd and at least 3")
    total = covered = 0
    previous = None
    changes = []
    for k in range(3, args.limit+1, 2):
        count, defect_count = verify(k)
        total += count
        covered += count*k
        if defect_count != previous:
            changes.append((k, defect_count))
            previous = defect_count
    print("Changes (first k, winning defect count):", changes)
    print(f"PASS: {total} rotation classes cover {covered} fixed-weight words.")
    print("Unique minimum modulo rotation, with overall complementation restored separately.")


if __name__ == "__main__":
    main()
