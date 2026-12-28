"""Exact checks for two-level.md. Python 3.10+, no external dependencies.

Run from the repository root: python -B kempe/two_level.py
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod


@dataclass(frozen=True)
class Pair:
    """a + b sqrt(2), using integer coefficients in the six-cell example."""
    a: int
    b: int = 0

    def __add__(self, other):
        if isinstance(other, Pair):
            return Pair(self.a+other.a, self.b+other.b)
        return Pair(self.a+other, self.b)

    __radd__ = __add__

    def __neg__(self):
        return Pair(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if isinstance(other, Pair):
            return Pair(self.a*other.a+2*self.b*other.b, self.a*other.b+self.b*other.a)
        return Pair(self.a*other, self.b*other)

    __rmul__ = __mul__


def linear(*terms):
    size = max(len(p) for _, p in terms)
    return [sum(k*p[i] for k, p in terms if i < len(p)) for i in range(size)]


def times(*factors):
    p = [1]
    for f in factors:
        result = [0]*(len(p)+len(f)-1)
        for i, x in enumerate(p):
            for j, y in enumerate(f):
                result[i+j] += x*y
        p = result
    return p


def at(p, x):
    return sum(c*x**i for i, c in enumerate(p))


def D(word, sign):
    return times(*([sign*t, 1] for t in word))


def P(word):
    if not word:
        return [0]
    return linear(*[(1, times(D(word[:j], -1), D(word[j+1:], 1)))
                    for j in range(len(word))])


def twice_L(word):
    return linear((1, P(word)), (-1, P(word[::-1])))


def S_palindrome(word):
    # Direct prefix expansion of D_+ sum Y_j.
    assert word == word[::-1]
    return linear(*[(1, times(D(word[:i], -1), D(word[i:], 1)))
                    for i in range(len(word)+1)])


def raw_numerator(word, high_first):
    # Independent backward recurrence for K = (1-w) f/w using y = -z:
    # K_j = (2 h_j x + (t_j-x) K_{j+1})/(t_j+x).
    num, den = [0], [1]
    for i in reversed(range(len(word))):
        h = 20+int((i % 2 == 0) == high_first)
        num = linear((2*h, [0]+den), (1, times([word[i], -1], num)))
        den = times([word[i], 1], den)
    return num, den


def waiting(rates):
    # Formal s, rates t_i = 1/tau_i. D(s) = D(0) Q(s) is monic, so
    # no divisions in Q(sqrt(2)) are needed. The events use c_N=1.
    den = times(*([t, 1] for t in rates))
    forward, reflected = [0], [0]
    for i in range(len(rates)-1, -1, -2):
        left, right = rates[:i], rates[i+1:]
        # (P_{i-1}-P_i) D(s) and (Z_{i-1}-Z_i) D(-s), one-based formulas.
        f = times([0, prod(left)], *([t, 1] for t in right))
        g = times([0, -2], *([t, 1] for t in left), *([t, -1] for t in right))
        forward = linear((1, forward), (1, f))
        reflected = linear((1, reflected), (1, g))
    return den, forward, reflected


def peel_waits(den, forward):
    # Keep the original common denominator throughout. The second-highest
    # numerator coefficient of V=A-c_1 gives lim sV(s)=d_1/tau_1.
    n = len(den)-1
    num = linear((1, forward), (-(n % 2), den))
    result = []
    for i in range(n):
        d = 1-2*((n-i) % 2)
        assert num[-1] == 0 and num[-2] != 0
        tau = Q(d*den[-1], num[-2])
        result.append(tau)
        num = linear((1, times([1, tau], num[:-1])), (-d, den))
    assert not any(num)
    return tuple(result)


def check_waits(word):
    den, forward, reflected = waiting(word)
    rev_den, rev_forward, rev_reflected = waiting(word[::-1])
    assert den == rev_den and reflected == rev_reflected
    assert forward[-1] == word[0] != word[-1] == rev_forward[-1]
    count = 0
    for n in range(1, 6):
        for waits in product((Q(1, 2), Q(2, 3), Q(5, 7)), repeat=n):
            den, forward, _ = waiting(tuple(1/t for t in waits))
            assert peel_waits(den, forward) == waits
            count += 1
    print("Exponential waits: same Q and C/B, different A;", count, "exact forward recoveries.")


def small_checks():
    # The coefficient identities are multi-affine. Two values per letter suffice.
    for w in product((1, 2), repeat=5):
        a, b, c, d, e = w
        p = P(w)
        assert p[3] == -4*a-2*b+2*d+4*e
        assert p[1] == 2*((e-a)*c*(b+d)+(b-d)*a*e)
        assert p[3]-P((d, e, c, b, a))[3] == 2*(3*(d+e)-4*a-2*b)

    # Enumerate *order types*, not a sample of possible metric values.
    def first_ok(w, s):
        return w.index(s) >= 3 and w[1] > s > w[2]

    counts = []
    for n in range(2, 6):
        count = 0
        for w in product(range(1, n+1), repeat=n):
            if set(w) != set(range(1, max(w)+1)):
                continue
            for v in set(permutations(w)):
                if w[0] == v[0] or w[-1] == v[-1]:
                    continue
                if not all(first_ok(x, y[0]) for x, y in
                           ((w, v), (v, w), (w[::-1], v[::-1]), (v[::-1], w[::-1]))):
                    continue
                count += 1
                assert n == 5
                if v[0] == w[-1] and v[-1] != w[0]:
                    w0, v0 = w[::-1], v[::-1]
                else:
                    w0, v0 = w, v
                a, b, c, d, e = w0
                if v0[0] != e:
                    assert v0 == (d, e, c, b, a) and d != e
                    assert w0.index(d) == v0[::-1].index(e) == 3
                else:
                    assert a != e and v0 in ((e, b, c, d, a), w0[::-1])
        counts.append(count)
    print("Ordered pairs of order types left for the coefficient test (N=2..5):", counts)


def explicit():
    word = (Pair(2), Pair(18, 12), Pair(2), Pair(18, -12), Pair(6, 6), Pair(6, 6))
    assert 17**2 > 2*12**2 and 23**2 > 2*12**2  # 1 < min t, max t < 41
    assert Pair(17, 12)*word[3] == word[1]
    assert word != word[::-1] and len(set(word)) == 4
    expected = [Pair(0), Pair(29664, 20736), Pair(0), Pair(176, 192), Pair(0), 6]
    assert P(word) == P(word[::-1]) == expected
    for first in (False, True):
        assert raw_numerator(word, first) == raw_numerator(word[::-1], first)
    print("Six-cell reverse pair: Q(sqrt(2)) certificate for both starting levels.")
    check_waits(word)

    # Clear denominators in the repeated-position ansatz. Coefficients of
    # x^(5-i) are homogeneous of degree i in the letters. After multiplying
    # each letter by 8(h+1), degrees in h are <=2i<=10; 11 nodes suffice.
    for h in range(1, 12):
        m = 8*(h+1)
        a, b = 16*h, 3*h*h+14*h-1
        p = P((a, m*h, a, m, b, b))
        assert p[0] == p[4] == 0
        assert p[2] == -8*(h-1)*(h*h-34*h+1)*(3*h+1)**2*(h+3)


def derivative_checks():
    # With mirror pairs, P is quadratic in each antisymmetric perturbation.
    # Its centered difference is an exact partial derivative, even when the
    # unperturbed letters repeat. Check (8) as an array of coefficients.
    for p in range(1, 7):
        half = [5, 9]+[2]*p
        m = len(half)
        word = half+half[::-1]
        for i in range(m):
            plus = word[:]
            plus[i] += 1
            plus[-1-i] -= 1
            minus = plus[::-1]
            # d(2L)/d(delta_i) = -4 V_i, so the difference equals -8 V_i.
            diff = linear((1, twice_L(plus)), (-1, twice_L(minus)))
            inner = word[i+1:len(word)-i-1]
            S = S_palindrome(inner)
            assert S == linear((Q(1, 2), D(inner, 1)), (Q(1, 2), D(inner, -1)),
                               (1, [0]+P(inner)))[:len(S)]
            if i > 0:
                assert at(S, half[i]) > 0
            V = times(*([-s*s, 0, 1] for s in half[:i]), S)
            assert diff[:-1] == [-8*c for c in V] and diff[-1] == 0
    print("Exact mirror derivatives for N=6,8,...,16.")


def check_thresholds():
    # Endpoint test W(v)<0 in increasingly narrow intervals above 9.
    for v in (Q(3, 5), Q(51, 100), Q(501, 1000), Q(5001, 10000)):
        p = 1
        while 1-v*sum(v**i for i in range(2*p+1))+v**(2*p+2) >= 0:
            p += 1
        width = ((1+v)/(1-v))**2
        assert width > 9
        print("Trial width", width, "has W(v)<0 at N =", 2*p+4)
    # Identity (9) has bidegree (4,2) after clearing denominators.
    for a, e in product(range(1, 6), range(6, 9)):
        U, V = Q(e-a, e+a), Q(a-1, a+1)
        left = (e+a)**2*(a+1)**2*(1-U*(1+V+V*V)+U*U*V*V)
        assert left == 5*a**4+(3+8*e-e*e)*a*a+e*e
    # In Q[s]/(s^2-5), (6+3s)^2 = (8+2s)(6+3s)+3.
    assert (6*6+3*3*5, 2*6*3) == (8*6+2*3*5+3, 8*3+2*6)
    print("Six-cell threshold identity: 6+3 sqrt(5).")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    small_checks()
    explicit()
    derivative_checks()
    check_thresholds()
