"""Exact finite checks for ring-abstract-height.md (Python 3.11+).

python -B verify_ring_abstract_height.py
python -B verify_ring_abstract_height.py 10001
python -B verify_ring_abstract_height.py 29 --word

Only integer comparisons decide the minima.  The routine for k >= 163
uses 17 levels per cut; the small cases use the direct phase scan.  This
script does not assert any finite accuracy for an asymptotic limit.
"""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
from math import isqrt


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def second_differences(values):
    size = len(values)
    return [values[j-1]+values[(j+1) % size]-2*value
            for j, value in enumerate(values)]


def repair(values, numerator, scale):
    """x and alpha are scaled by 'scale'.  No assumption of odd length."""
    require(2*numerator <= scale <= 3*numerator, "repair parameter")
    require(all(0 <= x < scale for x in values), "not a unit cut")
    slopes = second_differences(values)
    require(all((x-numerator) % scale == 0 for x in slopes), "phase defect")
    raised = [x+scale*(d == numerator+scale) for x, d in zip(values, slopes)]
    require(all(d in (numerator, numerator-scale)
                for d in second_differences(raised)), "invalid repair")
    require(2*max(raised) < 3*scale-numerator, "height bound")
    return raised


def direct_scan(k):
    """Anchor x[0]=0, try every first increment b/k; use integer k*Y."""
    m = k//2
    best = None
    for b in range(k):
        x = [(b*i+m*(i*(i-1)//2)) % k for i in range(k)]
        slopes = second_differences(x)
        y = [v+k*(d == m+k) for v, d in zip(x, slopes)]
        if best is None or max(y) < max(best):
            best = y
    return best


def least_gap(k, cut, parity):
    """cut=4Q; return 4 times the least deficit on forced sites.

    s=2|u| has the given parity.  Test 2s < s**2-4Q-4jk <= k+1.
    For j >= 0 the first strict inequality is (s-1)**2 > 1+4Q+4jk.
    """
    best = k+2
    offset = cut-4*k
    for s in (parity, parity+2):
        gap = s*s-offset
        if 2*s < gap <= k+1:
            best = min(best, gap)
    for level in range(16):
        offset = cut+4*level*k
        s = isqrt(1+offset)+2
        s += (s-parity) % 2
        gap = s*s-offset
        require(2*s < gap and (s < 2 or (s-2)**2-offset <= 2*(s-2)),
                "first grid point must be strictly beyond the threshold")
        if gap <= k+1:
            best = min(best, gap)
    require(best <= k+1 and best*best < 256*k, "no short deficit")
    return best


def radial_scan(k):
    """Linear number of integer and integer-square-root operations."""
    require(k >= 163 and k % 2 == 1, "radial range")
    require(k*k-162*k+45 > 0, "universal candidate below A")
    m = k//2
    parity = (k+m) % 2
    best, selected = -1, None
    for r in range(k):
        twice_u = 2*r-(k+m)
        cut = (twice_u*twice_u-(k+1)) % (4*k)
        gap = least_gap(k, cut, parity)
        if gap > best:
            best, selected = gap, cut

    # Realize this cut with first slope zero.  The additive constant is
    # chosen by the cut, not assumed to be zero at this particular origin.
    x = []
    for i in range(k):
        twice_u = 2*((m*i) % k)-(k+m)
        value = (k+1+selected-twice_u*twice_u) % (4*k)
        require(value % 4 == 0, "phase scale")
        x.append(value//4)
    y = repair(x, m, k)
    require(min(y) == 0 and 4*max(y) == 4*k+(k+1)-best,
            "radial objective vs reconstructed lift")
    return y


def integrated_width(k, negatives):
    """Independent primitive from signs.  Return k times osc(V)."""
    steps = [k-1]*k
    for j in negatives:
        steps[j] -= 2*k
    slopes = [0]
    for s in steps:
        slopes.append(slopes[-1]+s)
    require(slopes[-1] == 0 and sum(slopes) % k == 0, "period of slopes")
    mean = sum(slopes)//k
    values = [0]
    for s in slopes[1:]:
        values.append(values[-1]+s-mean)
    require(values[-1] == 0, "period of primitive")
    return max(values)-min(values)


def solve(k):
    require(k >= 3 and k % 2 == 1, "odd k >= 3 required")
    m = k//2
    y = radial_scan(k) if k >= 163 else direct_scan(k)
    x = [v % k for v in y]
    require(min(y) == 0 and y == repair(x, m, k), "nonminimal representation")
    differences = second_differences(y)
    negatives = [i for i, d in enumerate(differences) if d == m-k]
    width = 2*max(y)
    require(len(negatives) == m and integrated_width(k, negatives) == width,
            "reconstruction of the original sign problem")
    raw = second_differences(x)
    counts = (raw.count(m+k), raw.count(m-2*k))
    return width, negatives, counts


def verify_repair():
    count = 0
    for size in range(3, 18):
        scale = 2*size
        for r in range((size+2)//3, size//2+1):
            for b in range(scale):
                if (size*b+r*size*(size-1)) % scale:
                    continue
                for a in range(scale):
                    x = [(a+b*i+r*i*(i-1)) % scale for i in range(size)]
                    repair(x, 2*r, scale)
                    count += 1
    print(f"PASS: {count} periodic lifts with alpha in [1/3,1/2].")


def report(k, word=False):
    width, negatives, counts = solve(k)
    # floor(10^4 * sqrt(k) * (5/2 - min osc V)), printed for comparison.
    diff = 5*k-2*width
    require(diff >= 0, "negative displayed correction")
    correction = isqrt(diff*diff*10**8//(4*k))
    print(f"k={k}: min osc V={Fraction(width,k)}, "
          f"scaled correction in [{correction},{correction+1})/10000, "
          f"cut defects (+,-)={counts}.")
    if word:
        ones = set(negatives)
        print("One minimizing word:", "".join("1" if i in ones else "0"
                                               for i in range(k)))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs="?")
    parser.add_argument("--word", action="store_true")
    args = parser.parse_args()
    if args.k is not None:
        if args.k < 3 or args.k % 2 == 0:
            parser.error("k must be odd and at least 3")
        report(args.k, args.word)
        return
    verify_repair()
    count = 0
    for k in range(3, 20, 2):
        best = None
        for negative in combinations(range(k), k//2):
            value = integrated_width(k, negative)
            best = value if best is None else min(value, best)
            count += 1
        require(solve(k)[0] == best, ("full sign search disagrees", k))
    print(f"PASS: all {count} labeled fixed-weight words through k=19.")
    for k in range(163, 302, 2):
        require(solve(k)[0] == 2*max(direct_scan(k)), ("radial vs direct", k))
    print("PASS: radial and direct minima for all odd k in [163,301].")
    for k in (3, 13, 57, 163, 501, 1001, 10001, 100001):
        report(k)


if __name__ == "__main__":
    main()
