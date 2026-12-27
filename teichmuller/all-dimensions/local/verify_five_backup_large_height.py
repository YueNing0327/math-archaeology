"""Directed entropy-variance certificates for five-backup-large-height.md."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache

from verify_six_height import kernel_and_derivative
from ramp_constants import C, I, SCALE, interval, log_bounds, power, require


P = Q(8)
GAMMA = 1-1/P
LEFT, RIGHT = Q(".001"), Q(".90")
RHO = Q(".116")
# cap on xi -> (entropy coefficient at m=0, at m=.30).
# None denotes unrestricted scale.  Zero denotes the *old* height kernel.
CHARGES = {
    Q(2): (Q(".511320"), Q(".346525")),
    Q("2.5"): (Q(".537546"), Q(".366991")),
    Q(3): (Q(".556070"), Q(".380938")),
    Q("3.5"): (Q(".569700"), Q(".390804")),
    Q(4): (Q(".580043"), Q(".397972")),
    Q(5): (Q(".594452"), Q(".407262")),
    None: (Q(".625230"), Q(".418323")),
    Q(0): (Q(".973972"), Q(".860527")),
}


def constants():
    require(2*C.lo*RHO > Q(".16")*SCALE, "rho <= .116")
    require(RHO/(Q(".5")+RHO) < Q(".19"), "middle columns")
    for x in (Q(".08"), RIGHT):
        require((-x*log_bounds(interval(x))).lo > Q(".09")*SCALE, "middle entropy")
        require(x*(1-x) > Q(".07"), "middle variance")
    require(Q(".19")*3/8 < Q(".09") and Q(".19")/4 < Q(".07"), "middle bound")
    require((-log_bounds(1-interval(RIGHT))).hi < 3*RIGHT*SCALE and 6*RHO < 1,
            "entropy ratio")
    require(3*Q(".08") < Q(".5")*Q(".92"), "short terminal cap")
    require((-log_bounds(interval(".08"))-1).lo > Q(".84")*SCALE,
            "short entropy derivative")
    require(2*Q(".84")*Q(".508") > 2*RHO, "short slope")
    require(Q(".92")**8 > Q(".5") and GAMMA*((P+1)/2-1) > 2*RHO, "old slope")
    require((-log_bounds(interval(LEFT))).lo > 6*SCALE, "log tail")
    e = (P-1)/(1+GAMMA)
    ratio = interval(e/P)/power(1-interval(LEFT), interval(P-1))
    require((e*power(ratio, interval(GAMMA))).hi < 2*SCALE, "K <= 2u(1-u)")


def column_bounds(cap, a, m):
    require(min(a, m) >= 0, "nonnegative coefficients")
    if cap == 0:
        require(a > RHO*(P-1) and 12*a > P-1, "old kernel, middle and short")
        require(RIGHT*(a+m) > max(Q(".5"), RHO*(P-1)), "old long")
        require(Q(".19")*GAMMA/2 < a*Q(".09")+m*Q(".07"), "old middle cutoff")
    else:
        k = Q(1) if cap is None else cap/(1+cap)
        require(Q(".5") <= k <= 1 and a+m >= Q(".508"), "new short")
        require(RIGHT*(a+m) > max(k/2, 3*RHO), "new long")
        require(6*a+m >= 1, "new short tail")


@lru_cache(None)
def terminal(cap):
    return power(1+interval(cap), interval(-GAMMA))


@lru_cache(None)
def evaluate(low, high, cap):
    u = I(low, high)
    if cap is None:
        return kernel_and_derivative(u, P)
    r = 1-u
    square = r*r
    fourth = square*square
    eighth = fourth*fourth
    if cap == 0:
        return GAMMA*r*(1-eighth), GAMMA*((P+1)*eighth-1)
    test = 1+cap*eighth-(1+cap)*power(r, interval(P/(1+GAMMA)))
    if test.hi <= 0:
        return evaluate(low, high, None)
    common = power(1+cap*eighth, interval(-GAMMA))
    value = r*(common-terminal(cap))
    slope = terminal(cap)+((P-2)*cap*eighth-1)*common/(1+cap*eighth)
    if test.lo >= 0:
        return value, slope
    other = evaluate(low, high, None)
    return tuple(I(min(v.lo, q.lo), max(v.hi, q.hi))
                 for v, q in zip((value, slope), other))


def margin(left, right, cap, a, m):
    domain = I(interval(left).lo, interval(right).hi)
    mid = interval((left+right)/2)
    _, slope = evaluate(domain.lo, domain.hi, cap)
    point, _ = evaluate(mid.lo, mid.hi, cap)
    derivative = -2*a*(1+log_bounds(domain))+2*m*(1-2*domain)-slope
    bound = max(-derivative.lo, derivative.hi)
    gap = -2*a*mid*log_bounds(mid)+2*m*mid*(1-mid)-point
    return (gap-(right-left)/2*I(bound, bound)).lo


def certify(cap, a, m, refine):
    column_bounds(cap, a, m)
    pending = [(LEFT, RIGHT, 0, refine)]
    count, minimum = 0, SCALE
    while pending:
        left, right, depth, extra = pending.pop()
        low = margin(left, right, cap, a, m)
        if low > 0 and extra == 0:
            count += 1
            minimum = min(minimum, low)
            continue
        require(depth < 32, f"failed cap={cap}, a={a}, m={m}, u={left}..{right}")
        mid = (left+right)/2
        extra -= int(low > 0)
        pending.extend([(left, mid, depth+1, extra), (mid, right, depth+1, extra)])
    return count, minimum


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--refine", type=int, choices=range(3), default=0)
    refine = parser.parse_args().refine
    constants()
    total, least = 0, SCALE
    for cap, costs in CHARGES.items():
        rows = [certify(cap, a, m, refine) for a, m in zip(costs, (Q(0), Q(".30")))]
        count = sum(n for n, _ in rows)
        gap = min(l for _, l in rows)
        label = "all" if cap is None else "old" if not cap else str(cap)
        print(label, count, "intervals; gap x1e12 >=", gap*10**12//SCALE)
        total += count
        least = min(least, gap)
    print("PASS: 16 pairs;", total, "closed intervals; minimum x1e12 >=", least*10**12//SCALE)


if __name__ == "__main__":
    main()
