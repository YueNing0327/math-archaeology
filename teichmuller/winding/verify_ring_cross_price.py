"""Integer/rational certificates for the price transfer in ring-cross-price.md.

Run python -B verify_ring_cross_price.py (also valid with -O). Inputs:
the Lie ideal inclusion, symbol/flow formulas, injectivity at the anchor,
and the two 89-weight seed certificates. This tests their integer and
highest-degree consequences, not the upstream Lie or motivic assertions.
No floating point arithmetic or enumeration up to the target weight.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import gcd


def require(test, context):
    if not test:
        raise ArithmeticError(context)


# The construction seed has physical degree 25, not the double-flow
# degree 27. Both have the same universal degree upper bound 47.
B = 89
BOUND = 47
INCREMENT = 24
SKIP = B-INCREMENT
MINIMUM = 201


@dataclass(frozen=True)
class Case:
    name: str
    drop: int
    price: Q
    budget: int
    proposed: int
    onset_loss: int
    period: int
    exact_loss: int
    improved: int
    slope: Q
    intercept: int


CASES = (
    Case("C,s,a", 24, Q(89, 41), 6891, 2000, 216, 178, 10686,
         1040, Q(18263, 41), 35815),
    Case("b", 26, Q(9), 6301, 6000, 109, 356, 5432,
         4138, Q(1183), 3657),
)


def verify_repetition():
    # If both 3h and 5h are divisible by w then so is (2*3-5)*h=h,
    # impossible since 0<h=w-d<w. This covers all w; the loop below
    # checks the signs and the indexing by multiplying actual symbols.
    require(2*3-5 == 1, "Bezout")
    seen = set()
    for w in range(4, 121):
        for d in range(3, w):
            h = w-d
            ell = 3 if (3*h) % w else 5
            seen.add(ell)
            require((ell*h) % w, "resonance in the initial choice")
            # First right-add ell. T has k copies of X and one odd cut.
            weight, degree = w+ell, d+ell-1
            for k in range(1, 9):
                require((weight, degree) == (k*w+ell, k*(d-1)+ell), "repeated type")
                determinant = d*(weight-degree)-degree*h
                require(determinant == k*w-ell*h != 0, ("determinant", w, d, k))
                require(degree-1-k*(d-1) == ell-1 <= 4, "price surcharge")
                weight, degree = w+weight, d+degree-1
    require(seen == {3, 5}, "both choices needed")
    print("PASS: nonresonance and the surcharge ell+lambda*(ell-1).")


def min_parts(T):
    return 2-T % 2


def max_parts(T):
    # T-3j is the smallest nonnegative even number congruent to T mod 3.
    return (T-2*((-T) % 3))//3


def dimension(R):
    require(R >= MINIMUM, ("odd budget", R))
    k, t = divmod(R-MINIMUM, B)
    T = MINIMUM+t
    span = SKIP*k+max_parts(T)-min_parts(R)
    require(span >= 0 and span % 2 == 0, ("parity", R))
    return 1+span//2


def minimum_onset(R, case):
    count = dimension(R)
    # Single: two point constraints and (m/2-1) preceding even jets.
    # Double: three points and two lists of (m/2-1) preceding jets.
    return 2*count-4 if case.drop == 24 else 2*((count-2)//2)


def verify_choices():
    require(BOUND < 2*INCREMENT and gcd(B, INCREMENT+1) == 1,
            "low-degree bracket hypotheses")
    # For the kth bracket count, the deficiency from d0+R is 65k+j.
    # Check consecutive intervals when T and T-89 are both legal.
    # T -> T+6 preserves the left endpoints and raises both right ends by 2.
    for T in range(MINIMUM+B, MINIMUM+B+6):
        low, high = min_parts(T), max_parts(T)
        next_low, next_high = SKIP+min_parts(T-B), SKIP+max_parts(T-B)
        require(next_low-low in (64, 66) and next_high-high in (34, 36),
                ("interval growth", T))
        require(next_low <= high+2, ("hole", T))
        for t in (T-B, T):
            require(min_parts(t+6) == min_parts(t) and max_parts(t+6) == max_parts(t)+2,
                    ("six-step shift", t))
    losses = []
    for R in range(MINIMUM, MINIMUM+356):
        # Sample nonresonant integer inputs. The same residue argument
        # applies in general: 89*a-25*weight = -25*(w0+R) mod 89.
        d0 = 51
        w0 = 76 if (76+R) % B else 77
        degrees = set()
        for k in range((R-MINIMUM)//B+1):
            T = R-B*k
            for j in range(1, T//3+1):
                if (T-j) % 2:
                    continue
                last = T-3*(j-1)
                require(last >= 3 and last % 2, "odd completion")
                weight = w0+3*(j-1)+last
                degree = d0+2*(j-1)+last-1
                for _ in range(k):
                    require(degree > BOUND and
                            (B*degree-(INCREMENT+1)*weight) % B != 0, "bracket symbol")
                    weight += B
                    degree += INCREMENT
                require((weight, degree) == (w0+R, d0+R-SKIP*k-j), "order of brackets")
                require(degree < weight, "anchor degree")
                degrees.add(degree)
        count = dimension(R)
        require(degrees == set(range(min(degrees), max(degrees)+1, 2)), "degree set")
        require(len(degrees) == count >= 6 and max(degrees) == d0+R-min_parts(R),
                "dimension")
        require(dimension(R+178) == count+65, "two more construction brackets")
        losses.append(SKIP*R-178*count)
    require(max(losses) == 10330 < 178*106, "uniform dimension bound")
    print("PASS: P >= 65R/178-5165/89; all overlapping degree intervals.")


def verify_budget(case):
    delta, period = case.drop, case.period
    gap = B-delta
    require(BOUND < 2*delta < B, "flow bounds")
    # n=m+k*gap+l, M=m-k*delta, 1<=l<=gap. If M<=B or M<2l+2
    # then M<=max(B-1,2l), because M is even and B odd.
    worst = max(gap*M-delta*ell for ell in range(1, gap+1)
                for M in (B-1, 2*ell))
    require(worst+1 == case.budget, ("terminal window", case.name))
    gain = B*130-delta*period
    beta = Q(gain, period)
    require(beta == (41 if delta == 24 else Q(13, 2)), "net slope in R")
    require(case.price == 1+2*delta/beta, "price cancels d0")
    loss = []
    for R in range(MINIMUM, MINIMUM+period):
        m = minimum_onset(R, case)
        count = dimension(R)
        used = 2+(m//2-1) if delta == 24 else 3+2*(m//2-1)
        require(used < count <= used+(1 if delta == 24 else 2), "constraints")
        require(m % 2 == 0 and 2 <= m <= R, "onset range")
        require(minimum_onset(R+period, case) == m+130, "onset shift")
        loss.append((beta+delta)*R-B*m)
    require(max(loss) == case.exact_loss <= B*case.onset_loss, "onset loss")
    # R >= (W-w0-d0-4)/2; n <= d0+R+4. Hence
    # B*m-delta*n >= beta*R - delta*d0 - loss - 4*delta.
    # Original coarse estimates alone imply the requested constants.
    for pad in (0, 1):
        offset = case.proposed-72*pad-case.price*(48*pad+1)-4
        require(offset/2 >= MINIMUM, "enough room after padding")
        require(beta*offset/2-B*case.onset_loss-4*delta >= case.budget,
                ("target margin", case.name, pad))
    print(f"PASS: {case.name}: budget={case.budget}, lambda={case.price}, "
          f"K={case.proposed}; sharper lower bound 89*m >= "
          f"{beta+delta}*R-{case.exact_loss}.")
    return gain


def choose(W, weight, degree):
    R = (W-weight-degree-1)//2
    if (weight+R) % B == 0:
        R -= 1
    return R, W-weight-R


def verify_padding(case, gain):
    # Without padding d>=48, the improved price bound is immediate.
    target = case.improved
    offset = target-case.price-4
    require(Q(gain, case.period)*offset/2-case.exact_loss-4*case.drop >= case.budget,
            "unpadded improvement")
    require((target-case.price*49-72-4)/2 >= MINIMUM, "improved domain")
    # For the 45 other inputs it suffices to maximize c independently
    # at 4. At fixed R that increases W and decreases the window score.
    # R+period changes m_min by 130; score increases by gain > 0.
    excesses = []
    for d in range(3, 48):
        d0 = d+24*(3-1)
        require(d0 > BOUND and 24*3 == 72, "preliminary E cuts")
        for R0 in range(MINIMUM, MINIMUM+case.period):
            score = B*minimum_onset(R0, case)-case.drop*(d0+R0+4)
            last = (case.budget-1-score)//gain
            if last < 0:
                continue
            R = R0+case.period*last
            excesses.append(72+d0+2*R+4-case.price*(d-1))
            require(score+gain*last < case.budget <= score+gain*(last+1),
                    ("padded threshold", R, d))
    require(max(excesses) < target and int(max(excesses))+1 == target,
            ("padded improvement", case.name))
    print(f"PASS: {case.name} improved uniform K={target}; "
          f"largest padded bad excess <= {max(excesses)}.")


def verify_repeat_threshold(case, gain):
    # L0 in ring-tower-symbol.md has weight 211, degree 109, h=102.
    # The first right-added 3 already works. With r copies, the type is
    # w0=211*r+3, d0=108*r+3, with no padding.
    require(3*102 % 211 != 0 and 211+108*case.price == case.slope, "repeated price")
    require(case.period % B == 0, "fixed weight residue")
    # For any allowed R, c is 1 or 2. Values 3,4 are also possible
    # exactly when R+1 was the forbidden unadjusted choice.
    for w0 in range(B):
        for R in range(MINIMUM, MINIMUM+B):
            d0 = 111
            actual = [c for c in range(1, 5) if choose(w0+d0+2*R+c, w0, d0)[0] == R]
            expected = [] if (w0+R) % B == 0 else (
                [1, 2, 3, 4] if (w0+R+1) % B == 0 else [1, 2])
            require(actual == expected, "rounding residue")

    # Advance r by a period preserving w0 modulo 89. All failing-block
    # indices then shift by 'jump', so W-slope*r remains unchanged.
    period_r = gain//gcd(gain, case.drop*108)
    jump = case.drop*108*period_r//gain
    require(period_r % B == 0 and jump*gain == case.drop*108*period_r,
            "period of r")
    require(319*period_r+2*case.period*jump == case.slope*period_r,
            "affine shift")
    classes = [(R, B*minimum_onset(R, case)-case.drop*(3+R))
               for R in range(MINIMUM, MINIMUM+case.period)]
    failures = []
    for r in range(1, period_r+1):
        w0, d0 = 211*r+3, 108*r+3
        maximum = 0
        for R0, score in classes:
            if not (w0+R0) % B:
                continue
            c = 4 if not (w0+R0+1) % B else 2
            # W=w0+d0+2R+c, n=d0+R+c. Only the largest c matters.
            base = score-case.drop*(108*r+c)
            last = (case.budget-1-base)//gain
            require(last >= 0 and base+gain*last < case.budget <= base+gain*(last+1),
                    ("repeated threshold", R0, r))
            maximum = max(maximum, w0+d0+2*(R0+case.period*last)+c)
        require(maximum > w0+d0+2*(MINIMUM-1)+4, "all smaller R excluded")
        failures.append(maximum*case.slope.denominator-r*case.slope.numerator)
        # Recompute the last failing row and the first guaranteed one
        # directly, including the fine splitting and both range endpoints.
        for W in (maximum, maximum+1):
            R, n = choose(W, w0, d0)
            lower = minimum_onset(R, case)
            upper = d0+R
            require((w0+R) % B and lower <= upper < n <= upper+4, "residual interval")
            require((B*lower-case.drop*n >= case.budget) == (W > maximum),
                    "last failure")
            if W > maximum:
                for m in (lower, upper-upper % 2):
                    k, ell = divmod(n-m-1, B-case.drop)
                    ell += 1
                    M = m-case.drop*k
                    require(k >= 0 and n == k*B+M+ell and M > B and M >= 2*ell+2,
                            "odd cuts after propagation")
    require(max(failures)+1 == case.intercept, "repeated intercept")
    print(f"PASS: {case.name} repeated L0, {case.slope.denominator}*W >= "
          f"{case.slope.numerator}*r+{case.intercept}; "
          f"liminf lower bound {1/case.slope}.")


if __name__ == "__main__":
    verify_repetition()
    verify_choices()
    for parameters in CASES:
        gain = verify_budget(parameters)
        verify_padding(parameters, gain)
        verify_repeat_threshold(parameters, gain)
    print("Arithmetic certificates only; failure of a bound is not a mathematical obstruction.")
