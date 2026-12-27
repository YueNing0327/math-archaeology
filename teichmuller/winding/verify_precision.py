"""Exact zero-misread counts for the anchor family, T=1, B=2**26 (absolute and mixed noise).

Run python -B verify_precision.py. Standard library, Python 3.11+.
Requires verify_winding.py, verify_gap.py and verify_anchor.py from this folder.
All decisions use integers or fractions. Bit estimates printed as fractions of
a bit are display values, not used to determine the packing number.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import prod
from verify_winding import require, log_bounds, LOG2, PI, show
from verify_gap import exp_bounds
from verify_anchor import ERROR, B

SCALE = 10**40
SHIFT = 6               # units of 1e-9, for T=1, B=2**26
UNIT = 10**9


def constants():
    require(B == 2**26 and B >= 512*25*exp_bounds(8).hi, "focus theorem range")
    # Anchor-focus (4). For data pairs, delta_j<=1/4. Linearize arctan
    # upwards. M*sinh(1/M)<=sinh(2)/2 for M>=1/2.
    cap = (exp_bounds(2).hi-exp_bounds(-2).lo)/4
    require(cap/(PI.lo*B*Q(7, 4))+ERROR < Q(SHIFT, UNIT), "uniform shift")
    require(ERROR == Q(2624, B**2), "anchor error constant")
    # T=1 case of the weighted cross-influence estimates.
    A = exp_bounds(4).hi
    require(2*2*A < B/2 and 1+Q(3,B)<2, "remote comparisons")
    require(160*(1+Q(1,3)+Q(1,63)) < 216, "weighted series")
    require(4/(1-A/B)**2 < 5 and 5+1728*A*A/B < 9, "focal changes")
    require(9*16*A/B < 1, "unchanged label cannot attain max")


@lru_cache(maxsize=None)
def normalized(n):
    """Bounds in units of 10^-40 on cosh(1/lambda)-1, for label n."""
    require(n >= 1, "negative label")
    base = n*UNIT-UNIT//2
    num = SCALE*UNIT*UNIT
    l = num//(base+SHIFT)**2
    h = -(-num//(base-SHIFT)**2)
    require(0 <= l <= h <= 5*SCALE, "cosh reduction")
    x = y = SCALE
    lo = hi = 0
    for i in range(1, 21):
        den = (2*i)*(2*i-1)*SCALE
        x = (x*l)//den
        y = -(-(y*h)//den)
        lo += x
        hi += y
    # Remaining ratios <=5/(41*42)<1/2. Outward rounding only.
    hi += 2*(-(-(y*h)//(41*42*SCALE)))
    return lo, hi


def first_below(start, value, index):
    """First n > start with normalized(n)[index] < value, by monotonicity."""
    require(value > 64, "need more working precision, or no next label")
    left, right = start, start+1
    while normalized(right)[index] >= value:
        right = start + 2*(right-start)
    while right-left > 1:
        mid = (left+right)//2
        if normalized(mid)[index] < value:
            right = mid
        else:
            left = mid
    return right


@lru_cache(maxsize=None)
def layer_codes(power, rho=Q(0)):
    """h = 2^-power. Match a constructive separation with an upper cover."""
    h = Q(SCALE, 2**power) if power >= 0 else Q(SCALE*2**(-power))
    require(isinstance(rho,Q) and 0 <= rho < 1, "relative tolerance")
    lower, upper = [1], [1]
    for order, index in ((lower, 0), (upper, 1)):
        while True:
            n = order[-1]
            # At rho=0: low(n)-high(next)>h or high(n)-low(next)>h.
            # At rho>0: apply factors 1-rho and 1+rho to the respective endpoints.
            # Singleton groups need no bound on the spread for the same label.
            stop = ((1-rho)*normalized(n)[index]-h)/(1+rho)
            if stop <= 0:
                break
            k = first_below(n, stop, 1-index)
            require(normalized(k)[1-index] < stop, "selected endpoint")
            require(k == n+1 or normalized(k-1)[1-index] >= stop, "covered block")
            order.append(k)
    require(len(lower)<=len(upper), "cover versus packing")
    return tuple(lower), tuple(upper)


def one_layer(power, rho=Q(0)):
    lower, upper = layer_codes(power,rho)
    return len(lower), len(upper)


@lru_cache(maxsize=None)
def contiguous(power):
    """Largest interval length with no skipped labels; require a sharp bound."""
    labels, _ = layer_codes(power)
    a = next((i for i, n in enumerate(labels) if n != i+1), len(labels))
    h = Q(SCALE, 2**power) if power >= 0 else Q(SCALE*2**(-power))
    # Lower witness contains 1,...,a; no interval of a+1 can pass.
    require(normalized(a)[1]-normalized(a+1)[0] <= h, ("interval converse", power))
    return a


def codebook():
    """Run-length encode successive steps of a certified label selection."""
    from itertools import groupby, pairwise
    rows = []
    for power in range(-1, 34):
        labels, cover = layer_codes(power)
        require(len(labels) == len(cover), ("codebook", power))
        steps = (b-a for a,b in pairwise(labels))
        rows.append([[step, sum(1 for _ in run)] for step, run in groupby(steps)])
    return rows


def count(precision, rho=Q(0)):
    """Half-gap readings: absolute 2^-precision plus relative rho."""
    if rho:
        require(rho >= Q(1,1000), "need a tighter same-label certificate")
        # Includes the anchor, where the sharper data-pair bound is not used.
        shift = 8*exp_bounds(4).hi/B
        x = Q(1,2)-shift
        log_spread = 2*shift*(1/x**2+2/x)
        require(log_spread < 2*rho, "same label intervals overlap")
    steps = []
    # r_j=2^(-28-2j), h=2*noise/r_j. The anchor is not a data pair.
    j = 1
    while True:
        power = precision-29-2*j
        pair = one_layer(power,rho)
        if pair == (1,1):
            break
        steps.append(pair)
        j += 1
    lo = prod(p[0] for p in steps)
    hi = prod(p[1] for p in steps)
    return lo, hi, steps


def full_prefix(k, precision):
    """If 1..2^k at each of the first k pairs must all be distinguished."""
    last = 2**k
    l0, h0 = normalized(last-1)
    l1, h1 = normalized(last)
    d = Q(2**(29+2*k),2**precision)
    # The spacing guarantee is smallest at the largest two labels because
    # the convex decreasing function has a fixed lambda step 1-2*SHIFT/UNIT.
    if l0-h1 > SCALE*d:
        return "yes"
    if h0-l1 <= SCALE*d:
        return "no"
    return "undecided"


def main():
    constants()
    for p in range(28, 65):
        lo, hi, rows = count(p)
        require(lo == hi, ("bounds not equal", p,lo,hi))
        sizes = [contiguous(p-29-2*j) for j in range(1, len(rows)+1)]
        require(contiguous(p-29-2*(len(rows)+1)) == 1, "no further intervals")
        dense = prod(sizes)
        require(1 <= dense <= lo, "contiguous vs arbitrary")
        if p % 4 == 0:
            whole = lo.bit_length()-1
            bits = str(whole) if lo == 1 << whole else show(log_bounds(lo)/LOG2,5)
            print(f"p={p}: {lo} layouts; {whole} whole bits;", bits, f"{len(rows)} active pairs")
        if p==64:
            print("  layer counts:",[x for x,y in rows])
            print("  consecutive:",sizes, dense, "layouts;", dense.bit_length()-1, "whole bits")
            require(dense == 904618136389663628279956312704, "consecutive benchmark")
    require(10*normalized(1)[0] > 27*SCALE and 25*normalized(2)[1] < 6*SCALE,
            "binary example with 80 percent relative tolerance")
    for rho, expected in (
        (Q(1,1000),34291371516781790894977176883200),
        (Q(1,100),107017482994154553273726873600),
        (Q(1,20),17129384856997281792000000),
        (Q(1,10),88882530265668851712000),
        (Q(1,2),3407425781760000),
        (Q(4,5),5058256896000),
    ):
        lo, hi, rows = count(64,rho)
        require(lo == hi == expected, ("mixed",rho,lo,hi))
        print(f"p=64 rho={rho}: {lo} layouts; {lo.bit_length()-1} bits; {len(rows)} pairs")
    for k in range(1, 21):
        cutoff = {1: 30, 2: 38}.get(k, 5*k+29)
        require(full_prefix(k,cutoff) == "yes", ("prefix",k))
        require(full_prefix(k,cutoff-1) == "no", ("prefix converse",k))
    from pathlib import Path
    from json import loads
    page = Path(__file__).with_name("precision.html")
    if page.exists():
        data = page.read_text(encoding="utf-8").split("const stepRuns = ",1)[1].split(";",1)[0]
        require(loads(data) == codebook(), "interactive codebook")
        print("PASS: offline label tables match the separation witnesses.")
    print("PASS: separated families and cover counts agree for all 37 precisions, p=28..64.")


if __name__ == "__main__":
    main()
