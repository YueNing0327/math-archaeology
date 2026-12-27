"""Finite four-hole staircase: directed comparison certificates, not a PDE solver.

Use Python 3.11+ with the adjacent verify_anchor, verify_gap and verify_winding
modules. Run python -B verify_staircase.py. No floating point is used.

Only the anchor A and the first data pair D are present (anchor.md). Set
sigma_A=2, sigma_D=1/lambda. We use the focal error bound in anchor-focus.md
and the analytic reduction: with positive anchor flux 1/2, the optimal real
data label s uniquely minimizes a convex cost, so at most floor(s), ceil(s)
can win. Uniqueness comes from the support comparison, not interval sampling.
"""
from fractions import Fraction as Q

from verify_anchor import atan_bounds, cosh_bounds, sinh_bounds
from verify_gap import exp_bounds
from verify_winding import Interval, PI, ceiling, decimal, log_bounds, require, show


B = 2**26
HALF = Q(1, 2)
ONE = Interval(Q(1), Q(1))
DELTA = Q(1, 10**6)  # simple strict majorant for 8 exp(2)/B
GAMMA = Q(1600, B**2)  # refined regular-field remainder, not calibration error
LAST = 100000
BETA_MAX = Q("3.2e-9")
CROSS = Q(7, (4*B)**2)
Y_ANCHOR = sinh_bounds(2)/(4*B)
A_REFINED = ((1+4*atan_bounds(Y_ANCHOR)/PI)/2).widen(GAMMA)


def constants():
    e2, ch = exp_bounds(2).hi, cosh_bounds(2).hi
    require(e2 < 8 and ch < 4 and B >= 8*exp_bounds(4).hi,
            "local geometry (S=2)")
    require(8*e2/B < DELTA, "focal error")
    # Delta_det = ac-kappa*b >= (1/2-2 delta)lambda - delta/2
    # >= lambda (1-5 delta)/2 for every lambda >= 1.
    det_ratio = HALF*(1-5*DELTA)
    require(det_ratio > 0 and
            (HALF-DELTA)*(1-DELTA)-DELTA*(1+DELTA) == det_ratio,
            "determinant lower bound per unit lambda")
    t_lower = 1/(1+2*DELTA)
    e_upper = 1/(1-2*DELTA) + DELTA/det_ratio
    require((HALF+DELTA)/det_ratio < 2*t_lower, "w <= 2T <= 2E")
    require(log_bounds(B/(1+ch)).lo > 2*e_upper and
            (1+HALF)/(HALF+DELTA) > e_upper,
            "collars force pair sums zero; anchor flux magnitude 1/2")

    # For E_upper(lambda)=1/(1-2 delta)+2 delta/(lambda(1-5 delta)),
    # (lambda+delta)(1-2 delta) E_upper(lambda) < lambda+4 delta.
    require(2*(1+DELTA)*(1-2*DELTA)/(1-5*DELTA) < 3,
            "strict coarse plateau inequality")

    # For U, the field maximizing Q_D, and H_D, the outer backgrounds
    # are H, H and 0, respectively. On both sampling circles the residual
    # field is bounded by 5(1+cosh 2)/B (anchor-focus.md, section 5).
    # Local hole values 0 are also permitted by the linear focal identity.
    require(2*(2+Q(16, 363)+Q(1, 12)) < 5 and
            5*(1+ch)*8*e2/B**2 < GAMMA, "regular-field replacement")
    # beta=lambda |H(3/4+i sinh(1/lambda)/(16B))|
    # <= 4 sinh(1)/(7 pi B), by atan(y)<=y and sinh(x)/x increasing.
    require(4*sinh_bounds(1).hi/(7*PI.lo*B) < BETA_MAX and
            BETA_MAX+GAMMA < DELTA and
            HALF-DELTA < A_REFINED.lo < A_REFINED.hi < HALF+DELTA,
            "refined coefficients within coarse bounds")
    # E <= 1/(2a_min) + 2 gamma/(lambda(1-5 delta)).
    # Multiply by 2a_min (lambda+beta_max+gamma) and bound the last
    # summand by 3 gamma. This yields the refined plateau upper edge.
    require(4*A_REFINED.lo*(1+BETA_MAX+GAMMA)/(1-5*DELTA) < 3,
            "strict refined plateau inequality")


def switch(m, refined=False):
    """Rational bracket between labels m-1 and m; m >= 2."""
    require(2 <= m <= LAST+2, "switch index")
    if refined:
        return Interval((2*m-1)*A_REFINED.lo-BETA_MAX-4*GAMMA,
                        (2*m-1)*A_REFINED.hi+BETA_MAX+GAMMA)
    return Interval(m-HALF-(2*m+3)*DELTA, m-HALF+2*m*DELTA)


def family():
    # Coarse plateau m:
    #   max(1,m-1/2+2m delta) <= lambda <= m+1/2-(2m+5)delta.
    # s >= m at the left endpoint, s < m+1 at the right. Moreover
    # lambda+4 delta <= (m+1/2)(1-2 delta), so E < (m+1/2)/(lambda+delta).
    # All margins below are affine in m: BOTH endpoints cover every
    # integer in the specified range, without sampling or a float loop.
    # Include the next plateau to certify both sides of the last switch.
    for m in (1, LAST+1):
        left = m-HALF+2*m*DELTA
        right = switch(m+1).lo
        require(HALF+(left-DELTA)/(1+2*DELTA) == m and
                HALF+(right+DELTA)/(1-2*DELTA) < m+1 and
                right+4*DELTA == (m+HALF)*(1-2*DELTA),
                "floor and cost on the entire coarse plateau")
        lam = m+Q(1, 4)
        require(max(1, left) < lam < right, "quarter-offset family")
        theta_min = HALF+(lam-DELTA)/(1+2*DELTA)-m
        theta_max = HALF+(lam+DELTA)/(1-2*DELTA)-m
        require(Q(".54999") < theta_min <= theta_max < Q(".95001"),
                "nearest integer loses for the quarter-offset family")
        # Refined plateau m: the complement of consecutive switch windows.
        left = (2*m-1)*A_REFINED.hi+BETA_MAX+GAMMA
        right = switch(m+1, True).lo
        require(HALF+(left-BETA_MAX-GAMMA)/(2*A_REFINED.hi) == m and
                HALF+(right+GAMMA)/(2*A_REFINED.lo) < m+1 and
                right+BETA_MAX+4*GAMMA == (2*m+1)*A_REFINED.lo and
                max(1, left) < lam < right, "refined plateau")
    for m in (2, LAST+1):
        coarse, fine = switch(m), switch(m, True)
        require(1 < coarse.lo < m-HALF < fine.lo < fine.hi < coarse.hi and
                fine.hi-fine.lo < Q("1.5e-7"), "uniform switch windows")
    print(f"PASS: for every integer m=1..{LAST}, lambda=m+1/4 has")
    print("  0.54999 < s-m < 0.95001 but label m beats all larger labels.")
    print(f"Switch m-1 -> m, 2 <= m <= {LAST+1}:")
    print("  coarse: m-1/2 + [-(2m+3), 2m] * 10^-6")
    print("  refined: strictly above m-1/2; width < 1.5e-7")
    for m in (2, 10, 11, LAST+1):
        print(f"  {m-1} -> {m}:", show(switch(m), 6),
              "refined", show(switch(m, True), 15))


def explicit_threshold():
    """Scalar implications of the uniform estimates in staircase-explicit.md."""
    R = Q(1,4*B)
    d = DELTA
    require(R == Q(1,2**28), "largest anchor radius")
    p = Q(9,256)
    require(8*R/p < Q(1,10**5) and 8/p < 256, "dipole far field")
    require(16*R**2/p**2+8*R**2/p < Q(1,10**10), "artanh argument derivative")
    require(2/p*(1+16*R**2/p+4*Q(1,10**10)) < 256, "far derivative")
    require(Q(1,512)+Q(1,1000) < Q(999,1000)/64, "translated disk")
    require(2*65536+256*6 < 200000 and 65536+512*6 < 200000, "aligned fields")
    require(4*4096*200000*R**2 < d, "translated normal derivatives")
    require(16*256*R < Q(1,10**4) and 32*65536*R**2 < d
            and 32*513*R < Q(1,10**4), "outer differences")
    require(1-9*R**2 > Q(99,100) and 10*Q(7,16)*4**4/4 == 280,
            "upper data density")
    require(2*sinh_bounds(2).lo*(1-16*R**2)/(1+4*R)**4 > 6
            and 6-768*280*R**2 > 5 and 280 < 64*5, "outer ratio")
    require((1-102*d)/(1+d) > Q(99,100) and 3*d/(HALF-d) < 10*d, "s monotone")
    require(2*d/(1-2*d) < 3*d and 3+102*3*d+15 < 20 and
            20/Q(".49") < 50, "lower support speed")
    require(1-294*d > Q(".99") and 64*(HALF+d)+1+d < 34 and
            Q(".99")/34 > Q(".02") > 50*d, "upper support speed")
    require(2*sinh_bounds(1).hi*Q("1.01")/(Q(3,4)**2*log_bounds(2).lo) < 7,
            "mutual conductance")
    require((64*(HALF+d)+1+d)/Q(".49") < 68 and
            68*CROSS < Q("6.61e-15"), "early switch")
    print("PASS: scalar thresholds for the support comparison, B >= 2^26.")


def beta_bounds(lam):
    y = sinh_bounds(1/lam)/(16*B)
    return 2*lam*(atan_bounds(y*4/7)+atan_bounds(y*4))/PI


def narrow_example():
    """Use the upper support in direction (64,1), not only the D-axis."""
    lam = Q("10.50000018330")
    a = A_REFINED
    b = (lam + (-beta_bounds(lam))).widen(GAMMA)
    s = HALF + b/(2*a)
    require(10 < s.lo and s.hi < 11-68*CROSS, "floor wins by support ratio")
    print("lambda = 10.50000018330: s =", show(s,18), "winner: 10")
    # Enclose beta for every point in the previous (coarser) switch window.
    coarse = switch(11,True)
    ylo = sinh_bounds(1/coarse.hi).lo/(16*B)
    yhi = sinh_bounds(1/coarse.lo).hi/(16*B)
    y = Interval(ylo,yhi)
    beta = 2*coarse*(atan_bounds(y*4/7)+atan_bounds(y*4))/PI
    correction = Interval(Q(0),68*CROSS)
    window = ((21*ONE-2*correction)*a+beta).widen(GAMMA)
    require(lam < window.lo and window.hi-window.lo < Q("1.6e-11")
            and window.hi < coarse.hi, "narrow switch")
    print("10 -> 11 support bracket:",show(window,18))
    # Outward constants used by the local interactive page on 10 <= lambda <= 11.
    require(10 < HALF+(10-DELTA)/(1+2*DELTA) and
            HALF+(11+DELTA)/(1-2*DELTA) < 12-68*CROSS, "only steps 10 and 11")
    require((Q("1e-12")*1000000017202 < 2*a.lo and
             2*a.hi < Q("1e-12")*1000000017204), "panel denominator")
    # atan(t)/t >= 1-t^2/3, 1+1/(6*11^2) <= sinh(sigma)/sigma <= 10*sinh(.1)
    require(sinh_bounds(Q(1,10)).hi/(4*B) < Q("1e-6"), "panel angle")
    beta_min = 4*(1+Q(1,6*11**2))*(1-Q("1e-12"))/(7*B*PI.hi)
    beta_max = 40*sinh_bounds(Q(1,10)).hi/(7*B*PI.lo)
    require(Q("2.713e-9") < beta_min-GAMMA and beta_max+GAMMA < Q("2.716e-9"),
            "panel shift")
    require(Q("10.500000183336876184") <= window.lo and
            window.hi <= Q("10.500000183352514735"), "panel bracket")
    print("PASS: panel constants and outward rounding thresholds.")


def point(lam, m, refined, minimum_theta):
    """Verify the two period corrections and a strict cost comparison."""
    require(lam >= 1, "data parameter")
    if refined:
        beta = beta_bounds(lam)
        a = A_REFINED
        b = (lam+(-beta)).widen(GAMMA)
        c = Interval(lam, lam).widen(GAMMA)
        kappa = Interval(Q(0), GAMMA)
        maximum = (lam+beta).widen(GAMMA)
    else:
        a = Interval(HALF, HALF).widen(DELTA)
        b = c = maximum = Interval(lam, lam).widen(DELTA)
        kappa = Interval(Q(0), DELTA)
    s = HALF + b/(2*a)
    theta = s-m
    require(minimum_theta < theta.lo <= theta.hi < 1, "floor and nearest")
    det = a*c-kappa*b
    require(det.lo > 0, "positive determinant")
    t = ONE/(2*a)
    e = t + kappa*theta/det
    w = a*theta/det
    # The exact period identities aE-kappa*w=1/2 and bE-cw=m-1/2
    # follow by substitution, not by treating repeated intervals independently.
    require(0 < w.lo <= w.hi < 2*e.lo, "admissible trial boundary values")
    rival = (m+HALF)/maximum.hi
    require(e.hi < rival, "strict comparison to every label >= m+1")
    print("lambda =", show(Interval(lam, lam), 11), "refined" if refined else "coarse")
    print("  s        ", show(s, 15))
    print("  E_trial <=", decimal(ceiling(e.hi*10**15), 15))
    print("  E_above >=", decimal((rival*10**15)//1, 15))
    print(f"  winner: {m}, not {m+1} (up to global complementation).")


if __name__ == "__main__":
    constants()
    family()
    point(Q("10.25"), 10, False, Q(".74997"))
    point(Q("10.499975"), 10, False, Q(".99995"))
    point(Q("10.50000017783"), 10, True, Q(".999999994"))
    explicit_threshold()
    narrow_example()
    print("PASS: directed bounds. Switch uniqueness uses the analytic proof.")
