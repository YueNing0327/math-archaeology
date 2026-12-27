"""Exact arithmetic for price-constants.md. Run: python -B price_constants.py."""
from fractions import Fraction as Q
from math import comb, factorial, lcm


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def certify(power):
    """Prove strict positivity on [0,1] in Bernstein form, subdividing if needed."""
    n = len(power)-1
    row = [x/comb(n,j) for j,x in enumerate(power)]
    scale = lcm(*(x.denominator for x in row))
    weights = [int(scale*x) for x in row]
    values = [sum(weights[j]*comb(i,j) for j in range(i+1)) for i in range(n+1)]
    stack = [(values,0)]
    count = depth = 0
    while stack:
        values, level = stack.pop()
        if min(values)>0:
            count += 1
            depth = max(depth,level)
            continue
        require(level<10, "positivity not proved")
        left, right = [], []
        # de Casteljau at 1/2, keeping both child rows scaled by 2^n.
        while values:
            left.append(values[0] << (len(values)-1))
            right.append(values[-1] << (len(values)-1))
            values = [a+b for a,b in zip(values,values[1:])]
        stack.extend([(left,level+1),(right[::-1],level+1)])
    return count,depth


def exp_minus_one_upper(x):
    require(0 <= x <= 1, "Taylor argument")
    return sum(x**j/factorial(j) for j in range(1,9)) + Q(3,factorial(9))


def root_lower(a, t, lower, gamma):
    # a^(1/gamma) < t, hence (1-a^(1/gamma))^gamma > lower.
    require(0 < a < 1 and 0 < t < 1 and 0 < lower < 1, "root domain")
    r, s = gamma.numerator, gamma.denominator
    require(a**s < t**r and lower**s < (1-t)**r, "root comparison")


def verify(p, c, d, wall, cutoff, terms, m_bound, small, large):
    gamma = 1-1/p
    require(5 <= p < 6 and c > d > 0, "power and prices")
    # R = sum x^(j-1)/j - gamma*(1+...+x^4+(p-5)*(x^4+x^5)/2).
    r = [Q(1,i)-(gamma if i<=5 else 0) for i in range(1,terms+1)]
    for i in (4,5):
        r[i] -= gamma*(p-5)/2
    print("p =", p, "log degree =", terms)
    print("c+xR: leaves, depth", *certify([c]+r))
    print("d+(1-x)R: leaves, depth",
          *certify([d+r[0]]+[y-x for x,y in zip(r,r[1:])]+[-r[-1]]))

    a, b, k = 1-wall*gamma/d, gamma/2, gamma+1
    require(a>0 and k>b>k*cutoff>0 and 0 < cutoff < 1, "monotonicity and convexity")
    M = 1 + a*cutoff/(b-k*cutoff)
    require(M*max(c,d)<Q(m_bound), "M multiplier")
    for which, factor, left, case in [
        ("small", wall, max(exp_minus_one_upper(c),
                            (1-cutoff)*exp_minus_one_upper(c*M)), small),
        ("large", d/gamma, (1-cutoff)*exp_minus_one_upper(c), large),
    ]:
        upper, lower, root = case
        require(left < Q(upper) < Q(lower), which+" endpoint")
        root_lower(factor,Q(root),Q(lower),gamma)
        print(which+" s: left <",upper,"<",lower,"< right")
    print("M*max(c,d) <",m_bound)


if __name__ == "__main__":
    verify(Q(5), Q(".652"), Q(".151"), Q(".14"), Q(".03"), 64, ".667",
           (".920", ".930", ".086"), (".892", ".899", ".1245"))
    verify(Q("5.011"), Q(".65753"), Q(".15112"), Q(".1405"), Q(".0336"), 96, ".675",
           (".9301", ".9304", ".08614"), (".8988", ".8989", ".12460"))
    print("PASS: separate rational certificates for p=5 and p=5.011.")
