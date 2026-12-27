"""Rational constants for the old-label slope bound in six-small-slope.md."""
from fractions import Fraction as Q


def log_bounds(x):
    """For x in (1,3], sum 2 atanh((x-1)/(x+1)) through degree 39."""
    t = (x-1)/(x+1)
    assert 0 < t <= Q(1, 2)
    lower = 2*sum(t**k/k for k in range(1, 40, 2))
    return lower, lower + 2*t**41/(41*(1-t*t))


def verify():
    d, cap, maximum = Q(".157"), Q("1.04715"), Q("1.0472")
    upper, curvature, slope = Q("1.851"), Q(".52"), Q(".38")
    joining = Q(".535")
    log_two_low, log_two_high = log_bounds(Q(2))
    assert Q(".6931") < log_two_low < log_two_high < Q(".6932")
    assert 0 < cap < maximum and 1+d+log_two_high < upper < 2
    # max exp(-y)*(upper-1+y) = exp(upper-2) < 1/(3-upper)
    assert maximum < 3-upper
    assert (maximum-joining)/upper > curvature-slope

    log_join_low, log_join_high = log_bounds(1+joining)
    log_cap_low, _ = log_bounds(1+cap)
    first_high = 4*log_join_high
    last_low = 5*log_cap_low-log_two_high
    assert Q("1.7") < 4*log_join_low < first_high < Q("1.7142")
    assert first_high < 4*log_two_low and 4*log_two_high < Q("2.889") < last_low
    # Check that the linear ramp and plateau occur before t1.
    costs = [4*((1+joining)*v-joining) for v in (log_join_low, log_join_high)]
    b1, m1 = Q(".35")/3-Q(".06")/4, Q(".29")
    assert m1 == Q(".35")-Q(".06")
    for cost in costs:
        denominator = 2*(b1-joining+cost)
        assert denominator > 0
        rate = (joining-m1)**2/denominator
        assert slope < Q(".518") < rate < curvature
        assert 1 < 1+(joining-m1)/rate < Q("1.475")
    assert slope < (1+joining)/4 < Q(1, 2) < curvature
    assert slope < Q(2, 5) < (1+cap)/5 < curvature

    # Lower bound for the convex cubic on [0,1] via its tangent at .65.
    assert Q(".70")-Q(".36") > 0 and Q(".70")-Q(".18") == curvature
    x = Q(".65")
    value = Q(".35")*x*x-Q(".06")*x**3-slope*x
    derivative = Q(".70")*x-Q(".18")*x*x-slope
    floor, ceiling = -Q(".1164"), -Q(".0506")
    assert derivative < 0 and value+(1-x)*derivative > floor
    assert joining-slope*Q("1.7142") > floor
    assert cap-slope*Q("2.889") < ceiling
    assert ceiling-floor == Q(".0658") < Q(".067")
    print("PASS: reduction to the minimal length ratio, small and large slopes")
    print("B'(t)-B'(t-delta) < .38*delta + .0658 for B'(t) > .535")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify()
