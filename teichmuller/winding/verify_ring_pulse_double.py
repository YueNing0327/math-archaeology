"""Exact integer windows and two-component pulse transport.

Run with python -B verify_ring_pulse_double.py, also valid with -O.
Inputs, NOT checked here: the two Lie seeds, the injectivity and degree
claims in ring-anchor-transfer.md and ring-pulse-odd.md, and the final cut
criterion in ring-pulse-source.md. This script checks the integer reduction
for every r, W by residues, and independently expands finite Laurent jets.
"""
from fractions import Fraction as Q
from math import gcd


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


# First seed: odd cuts of total weight T precede the k brackets with Y.
PRE_WEIGHT, PRE_DROP, PRE_BOUND = 49, 14, 27
# Second seed: the common kernel and tangent flow.
B, DROP, DEGREE_LIMIT = 89, 26, 47
D = DROP+1
STEP = B-DROP
COARSE = B*182
FINE = 1+max(STEP*(B-1)-DROP, STEP*(2*STEP-DROP))


def maximum_parts(total):
    # Write T as odd parts >=3. The smallest possible excess T-3*j
    # is the unique number in {0,2,4} congruent to T modulo 3.
    return (total-2*((-total) % 3))//3


def dimensions(R):
    """N distinct degrees, then a guaranteed even lower bound on the onset."""
    require(R >= 122, ("insufficient extra weight", R))
    K, rem = divmod(R-122, 49)
    last = maximum_parts(114+rem)
    first = 2-R % 2
    width = 35*K+last-first
    require(width >= 0 and width % 2 == 0, ("degree interval", R))
    count = 1+width//2
    # Three point coordinates and two even-jet conditions per preceding
    # level: 3+2*(m/2-1)=m+1. We need count >= m+2.
    onset = 2*((count-2)//2)
    return count, onset


def verify_degrees():
    require(PRE_BOUND < 2*PRE_DROP and DEGREE_LIMIT < 2*DROP < B, "seed degrees")
    require(gcd(PRE_WEIGHT, PRE_DROP+1) == 1, "bracket nonresonance")
    # The deficiency relative to 108*r+R-3 is 35*k+j. Each interval
    # advances by 34 or 36 on the left and by 18 or 20 on the right.
    # For T -> T+6 both right endpoints rise by 2, left endpoints stay.
    for total in range(163, 169):
        lo, hi = 2-total % 2, maximum_parts(total)
        lo1 = 35+2-(total-49) % 2
        hi1 = 35+maximum_parts(total-49)
        require((lo1-lo) in (34, 36) and (hi1-hi) in (18, 20), "endpoint growth")
        require(lo1 <= hi+2, ("interval gap", total))
        require(maximum_parts(total+6) == hi+2 and
                maximum_parts(total-49+6) == hi1-35+2, "six-step period")

    # K -> K+4 when R -> R+196. This keeps T at the final bracket,
    # and both parities, unchanged; the rightmost deficiency grows by 140.
    deficits, onset_deficits = [], []
    for R in range(122, 318):
        r = 1 if (211+R) % 49 else 2
        w = 211*r+R
        require(w % 49, "forbidden total weight")
        found = set()
        for k in range((R-122)//49+1):
            total = R-8-49*k
            parts = range(2-total % 2, total//3+1, 2)
            require(max(parts) == maximum_parts(total), ("parts", total))
            for j in parts:
                last = total-3*(j-1)
                require(last >= 3 and last % 2 == 1, ("odd completion", R, k, j))
                a = 108*r+5+2*(j-1)+last-1
                weight = 211*r+8+total
                require(a > PRE_BOUND, "initial degree")
                for _ in range(k):
                    require(a*PRE_WEIGHT != weight*(PRE_DROP+1), "resonance")
                    a += PRE_DROP
                    weight += PRE_WEIGHT
                require(weight == w and a == 108*r+5+14*k+total-j, "degree")
                found.add(a)
        count, onset = dimensions(R)
        require(found == set(range(min(found), max(found)+1, 2)), ("hole", R))
        require(len(found) == count and max(found) == 108*r+R-3-(2-R % 2),
                ("degree count", R))
        require(onset % 2 == 0 and onset+2 <= count < onset+4, "dimension cost")
        require(dimensions(R+196) == (count+70, onset+70), "196-step shift")
        deficits.append(5*R-14*count)
        onset_deficits.append(5*R-14*onset)
    require(max(deficits) == 14*34 and max(onset_deficits) == 14*37, "deficits")
    print("PASS: all degree residues; N >= 5R/14-34, onset >= 5R/14-37.")


def choose(W, r):
    R = (W-319*r-1)//2
    if not (211*r+R) % 49:
        R -= 1
    return R, W-211*r-R


def worst_remainder(r, R):
    """W = 319*r+2R+c. At fixed allowed R the largest c is 2 or 4."""
    if (211*r+R) % 49 == 0:
        return None
    return 4 if (211*r+R+1) % 49 == 0 else 2


def last_failure(r, budget):
    # Smaller R have W <= 319*r+246. Every residue R0+196*l with allowed
    # R0 has unchanged c, and score B*m_min-DROP*n growing by 1134 per l.
    bad = 319*r+246
    for R0 in range(122, 318):
        c = worst_remainder(r, R0)
        if c is None:
            continue
        n0 = 108*r+R0+c
        lower = dimensions(R0)[1]
        score = B*lower-DROP*n0
        last = (budget-1-score)//1134
        require(last >= 0, "the tested budgets must fail in each initial block")
        R = R0+196*last
        W = 319*r+2*R+c
        for shift in (0, 1):
            current = R+196*shift
            extra, n = choose(W+392*shift, r)
            count, onset = dimensions(current)
            require((extra, n) == (current, 108*r+current+c), "window inversion")
            require(onset+2 <= count and onset <= 108*r+extra < n, "lower window")
            require(n <= 108*r+extra+4, "upper window")
            require((B*onset-DROP*n >= budget) == bool(shift), "score crossover")
        bad = max(bad, W)
    return bad


def verify_windows():
    # The coarse target is n <= B*(m-182)/DROP. The optional sharper
    # target only uses M>B and M>=2*l+2 for l=1,...,B-DROP.
    require((B*70-DROP*196, DROP*108) == (1134, 2808), "period slopes")
    require(2808*147 == 1134*364 and 147 % 49 == 196 % 49 == 0,
            "r+147, R+196*364")
    require(319*147+392*364 == 3869*49, "W shift")
    for r in range(1, 50):
        for R in range(122, 171):
            actual = [c for c in range(1, 5) if choose(319*r+2*R+c, r)[0] == R]
            top = worst_remainder(r, R)
            require(actual == ([] if top is None else list(range(1, top+1))),
                    ("49 avoidance", r, R))
    # n=m+k*STEP+l gives STEP*M=B*m-DROP*n+DROP*l. As M is even,
    # any failure has M<=B-1 or M<=2*l. Enumerate the extremal bad values.
    require(FINE == 6301 and
            FINE-1 == max(STEP*m-DROP*ell for ell in range(1, STEP+1)
                          for m in (B-1, 2*ell)), "fine window budget")
    for budget, intercept3, intercept, examples in (
        (COARSE, 20277, 6758, [8010, 9311, 10608]),
        (FINE, 10009, 3333, [4582, 5877, 7180]),
    ):
        # r+147 sends every last failing block to the one 364 blocks
        # later. The expression 3W-3869r stays fixed and W-1290r falls.
        failures = [(r, last_failure(r, budget)) for r in range(1, 148)]
        require(max(3*W-3869*r for r, W in failures)+1 == intercept3, "rational line")
        require(max(W-1290*r for r, W in failures)+1 == intercept, "integer line")
        require([W+1 for _, W in failures[:3]] == examples, "first three")
        for r, W in failures:
            require(W > 319*r+246, "small R")
            require(W < 1400*r+8000, "proposed line")
            for boundary in (W+1, 1290*r+intercept, (3869*r+intercept3+2)//3):
                R, n = choose(boundary, r)
                count, lower = dimensions(R)
                upper = 108*r+R
                require(lower <= upper < n and B*lower-DROP*n >= budget,
                        ("boundary", budget, r, boundary))
                require((211*r+R) % 49 and lower+2 <= count, "boundary dimension")
                # Within this interval the budget is monotone in m.
                for m in (lower, upper-upper % 2):
                    k, tail = divmod(n-m-1, STEP)
                    ell = tail+1
                    M = m-k*DROP
                    require(k >= 0 and n == k*B+M+ell, "integer splitting")
                    require(M > B and M >= 2*ell+2, "terminal condition")
        print(f"PASS: budget {budget}; 3W >= 3869r+{intercept3} or "
              f"W >= 1290r+{intercept}; thresholds for r=1,2,3: {examples}")


# Small exact jet algebra Q[h,theta]/(h^3,theta^2). theta is the variation
# in the physical interval source L, NOT the original high-order pulse.
TAU = Q(3, 2)
SHIFT = Q(4, 3)


def add(out, i, e, v):
    if i <= 2 and e <= 1:
        out[i, e] = out.get((i, e), 0)+v


def multiply(x, y):
    out = {}
    for (i, e), a in x.items():
        for (j, f), b in y.items():
            add(out, i+j, e+f, a*b)
    return out


def translated(a, step):
    """First three ordinary coefficients of (1-step*h)^(-a)."""
    return (Q(1), a*step, a*(a+1)*step**2/2)


def direct_step(w, m, g, j, u, v):
    """Expand both endpoint terms of S_b * pulse_endpoint_derivative.

    The base kernel is K+theta*L, with [h^2]K=-5/96 and [h^2]L=1.
    At the midpoint use the two pulse amplitudes g,j with exponents
    w+m and w+m+4/3. u,v are the top momentum coefficients of S,delta S.
    Multiplication by h^(D-m) puts the predicted response at degree one.
    """
    joint = {}
    for right in (False, True):
        sign = 1 if right else -1
        # h times the endpoint derivative, through h^2.
        moment = {(0, 0): sign, (2, 0): sign*Q(-5, 48), (2, 1): sign*2}
        pulse = {}
        for e, value in enumerate((g, j)):
            alpha = w+m+e*SHIFT
            for i, t in enumerate(translated(alpha, TAU/2)):
                add(pulse, i, e, sign*(m+i)*value*t)
                if not right:
                    add(pulse, i+1, e, (alpha+i)*TAU*value*t)
        monomial = {(0, 0): Q(1)}
        for degree in range(1, D+1):
            if degree >= D-2:
                coefficient = {}
                for e, leading in enumerate((u, v)):
                    # Normalization s_(D-1)=-s_D'/2, also after variation.
                    # The two lower odd coefficients at degree D-2 are
                    # arbitrary and must drop out of these three orders.
                    value = {D: leading,
                             D-1: -TAU*(B-D+e*SHIFT)*leading/2,
                             D-2: Q(5-9*e, 7)}[degree]
                    alpha = B-degree+e*SHIFT
                    for i, t in enumerate(translated(alpha, TAU if right else Q(0))):
                        add(coefficient, i+D-degree, e, degree*value*t)
                part = multiply(multiply(monomial, coefficient), pulse)
                for (i, e), value in part.items():
                    add(joint, i, e, value)
            monomial = multiply(monomial, moment)
    for e in (0, 1):
        require(joint.get((0, e), 0) == 0, "cancellation of the two simple poles")
        value = joint.get((1, e), 0)
        require(joint.get((2, e), 0) == value*TAU*(w+B+m-DROP+e*SHIFT)/2,
                ("joint symmetry", m, e))
    return joint.get((1, 0), 0), joint.get((1, 1), 0)


def triangular_step(w, m, g, j, u, v):
    # In column order (j,g) the matrix is upper triangular.
    c_g = TAU*u*(D*w+B*m)
    c_j = TAU*u*(D*(w+SHIFT)+B*m)
    mixed = TAU*v*(D*w+(B+SHIFT)*m)
    require(c_g*c_j != 0, "invertible triangular propagation")
    return c_g*g, c_j*j+mixed*g


def verify_tangents():
    steps = 0
    for r, W in ((1, 4582), (2, 5877), (3, 7180), (1, 8010)):
        R, n = choose(W, r)
        m0 = dimensions(R)[1]
        k = (n-m0-1)//STEP
        require(m0-k*DROP > B and k > 1, "transport test length")
        for u, v in ((Q(1), Q(0)), (Q(2, 3), -Q(3, 7))):
            for gamma, source in ((Q(1), Q(0)), (Q(0), Q(1)), (Q(-3, 2), Q(5, 11))):
                g, j = gamma, source
                for i in range(k):
                    m, w = m0-i*DROP, 211*r+R+i*B
                    actual = direct_step(w, m, g, j, u, v)
                    expected = triangular_step(w, m, g, j, u, v)
                    require(actual == expected and actual != (0, 0), ("tangent", w, m))
                    if not gamma:
                        require(not actual[0], "tangent must not feed the base")
                    if not i and not source and v:
                        require(actual[1], "nonzero off-diagonal control")
                    g, j = actual
                    steps += 1
    print(f"PASS: {steps} rational double-pulse steps, both axes and mixed sources.")


def verify_combined_bounds():
    # ring-pulse-guide §2: each row expresses an affine inequality for ALL r.
    for weight, loss, p, u, a, c, slope, intercept, margin, offset in (
        (49, 14, Q(5, 7), 72, 72, 265, 463, 533, 0, 20),
        (89, 24, Q(5, 7), 72, 66, 339, 451, 681, Q(138, 7), Q(138, 7)),
        (89, 26, Q(5, 14), 37, 486, 1677, 1291, 3357, Q(27, 7), Q(65, 14)),
    ):
        step = weight-loss
        minimum = 1+max(step*(weight-1)-loss, step*(2*step-loss))
        require((319+2*a, 2*c+3) == (slope, intercept), "threshold substitution")
        factor = weight*p-loss
        require(factor > 0 and a+c >= 122, "degree range")
        require(factor*a-108*loss == margin >= 0, "linear surplus")
        require(factor*c-weight*u-4*loss-minimum == offset >= 0, "constant surplus")
        # Test both parities, including the R adjustment, at each residue.
        for r in range(1, 50):
            for W in range(slope*r+intercept, slope*r+intercept+100):
                R, n = choose(W, r)
                count, pair = dimensions(R)
                onset = 2*count-4 if p == Q(5, 7) else pair
                require(R >= a*r+c and count >= 6, "dimension range")
                require(onset >= p*R-u and n > 108*r+R, "onset range")
                require(weight*onset-loss*n >= minimum, "combined budget")
        print(f"PASS: B={weight}, drop={loss}, W >= {slope}r + {intercept}")


if __name__ == "__main__":
    verify_combined_bounds()
    verify_degrees()
    verify_windows()
    verify_tangents()
