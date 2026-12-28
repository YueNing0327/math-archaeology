"""Finite exact checks for the two growth classes in ring-memory-tail.md."""
from fractions import Fraction as Q
from math import comb
from verify_ring_edge_jets import generate, require

N = 52


def seq(items=()):
    line = list(items)
    return (line+[Q(0)]*(N+1))[:N+1]


def plus(a, b, c=1):
    return [x+c*y for x, y in zip(a, b)]


def scale(x, a):
    return [x*y for y in a]


def mul(a, b):
    return [sum(a[k]*b[i-k] for k in range(i+1) if a[k] and b[i-k])
            for i in range(N+1)]


def inv(a):
    b = [1/Q(a[0])]
    for i in range(1, N+1):
        b.append(-b[0]*sum(a[k]*b[i-k] for k in range(1, i+1) if a[k]))
    return b


def theta(a):
    return [i*x for i, x in enumerate(a)]


def shift(a):
    return [Q(0)]+a[:-1]


def check_input():
    s, r = [Q(1)], [Q(1)]
    for i in range(1, N+1):
        s.append(s[-1]*Q((6*i-5)*(6*i-3)*(6*i-1), 24*i))
        r.append(r[-1]*Q(3*i*(3*i-1)*(3*i-2), 3*i+Q(1, 2)))
    t = plus(scale(3, theta(s)), scale(Q(1, 2), s))
    left = shift(mul(s, plus(scale(6, theta(t)), scale(3, t))))
    right = plus(plus(shift(mul(t, t)), mul(s, s)), seq([1]), -1)
    require(left == right, "Wronskian")
    xs = [seq([1]), t]
    power = s
    for j in range(2, 15):
        coeff = s[:]
        for k in range(j):
            coeff = [(3*i+Q(1, 2)+k)*x/(k+1) for i, x in enumerate(coeff)]
        xs.append(mul(power, coeff))
        power = mul(power, s)
    require(scale(4, shift(xs[2])) == right, "second jet")
    for i in range(12):
        right = mul(mul(s, s), plus(scale(i+1, xs[i+1]),
                                    mul(s, xs[i]), -i-Q(1, 2)))
        require(scale((i+1)*(i+2)*(i+3), shift(xs[i+3])) == right, ("jets", i))
        j = [v*comb(3*k+i, i) for k, v in enumerate(r)]
        jp = [v*comb(3*k+i+1, i+1) for k, v in enumerate(r)]
        require(plus(scale(3, theta(j)), scale(i+1, j)) == scale(i+1, jp), "second branch")
    for w in (8, 11):
        poly = generate(w)[0]
        require(poly and not any(all(k == 2 for k in word) and value
                                 for word, value in poly.items()), ("quadratic input", w))
    print("PASS: Wronskian, jets through 14, two response laws and quadratic inputs.")
    return s, t


def check_tail(s, t):
    # All series below this line use eta=1/n. For a shift by j, take
    # the product of j exact rational ratios, not a numerical fit.
    shifts = [seq([1])]
    for i in range(N//2):
        den = seq([1])
        for offset in (5, 3, 1):
            den = mul(den, seq([6, -6*i-offset]))
        ratio = mul(seq([0, 0, 24, -24*i]), inv(den))
        shifts.append(mul(shifts[-1], ratio))
        require(shifts[-1][2*i+2] == Q(1, 9**(i+1)), ("degree", i))

    def module(g):
        a = seq()
        for j, data in enumerate(shifts):
            a = plus(a, data, g[j])
        return a

    si = inv(s)
    # (2 theta - 1) delta(phi) = S^{-2} delta(S).
    lhs = mul(module(mul(si, si)), mul(seq([0, 1]), inv(seq([2, -1]))))
    # 3 z/2 times delta(T) - (T/S)delta(S). The shift acts on n as well.
    # Compute n*h_(n-1)/h_n directly: removing an eta after truncation
    # would drop the last required coefficient.
    cubic = mul(mul(seq([6, -5]), seq([6, -3])), seq([6, -1]))
    nshift = mul(seq([0, 24]), inv(cubic))
    zdt = plus(scale(3, nshift), shifts[1], -Q(5, 2))
    rhs = scale(Q(3, 2), plus(zdt, module(shift(mul(t, si))), -1))
    require(lhs == rhs and lhs[1] == Q(1, 2), "shifted variation")
    print("PASS: rational Laurent identity for delta(phi) through n^(-%d)." % N)


if __name__ == "__main__":
    check_tail(*check_input())
