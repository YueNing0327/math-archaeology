"""Exact checks for delayed, physical-initial-point observability of a cut."""
from fractions import Fraction as Q
from math import comb, gcd, lcm

from verify_ring_edge_depth_finite import lifted, Transfer, insert, require
from verify_ring_bridge_poles import bracket


def onecut(a, b, c):
    middle = bracket(lifted(b), lifted(c), b, c)
    return bracket(lifted(a), middle, a, b+c)


def project(t, table, tag):
    return 288*t.project(table, tag)


def centered(t, table):
    return [project(t, table, tag) for tag in (0, 1)]


def combination(w):
    tables = [onecut(*terms) for terms in ((3, 3, 9), (5, 3, 7), (7, 3, 5))]
    t = Transfer(w)
    c, a = zip(*(centered(t, z) for z in tables))
    v = [c[i-2]*a[i-1]-c[i-1]*a[i-2] for i in range(3)]
    denominator = lcm(*(x.denominator for x in v))
    v = [int(x*denominator) for x in v]
    n = gcd(*v)
    require(n > 0, "two independent leading observations")
    v = [x//n for x in v]
    table = [sum(x*y for x, y in zip(v, values)) for values in zip(*tables)]
    require(not any(centered(t, table)), "physical point")
    print("normalized combination", v)
    return table


class VariableMomentum(Transfer):
    def initial(self):
        return tuple(self.u**j*2**(self.n-j) for j in range(self.n))


def profile(w, table):
    # u=2p and b=(2u+1)/4. s(b)=(-[F_a]/tau - b*[F_C])/w.
    t = VariableMomentum(w)
    samples = []
    for u in range(w+1):
        t.u = u
        c, a = centered(t, table)
        samples.append((-2*a/3-Q(2*u+1, 4)*c)/w)
    result = [Q(0)]*(w+1)
    term = [Q(1)]
    for i in range(w+1):
        for j, x in enumerate(term):
            result[j] += x*samples[0]
        samples = [y-x for x, y in zip(samples, samples[1:])]
        term = [(x*Q(-2*i-1, 2)+2*y)/(i+1)
                for x, y in zip(term+[0], [0]+term)]
    while result and not result[-1]:
        result.pop()
    require(result and len(result) <= w, "nonzero momentum symbol")
    return result


def first_variation(w, s):
    # U=(1-3h/2)^(1/3); v=1/(1-U^2). Clear (1-U^2)^d U^(3w).
    d = len(s)-1
    terms = [Q(0)]*(3*w+2*d+1)
    for off, sign, c in ((3*w, -1, Q(-1, 4)), (0, 1, Q(-5, 4))):
        for j, coefficient in enumerate(s):
            for k in range(j+1):
                a = coefficient*comb(j, k)*sign**k*c**(j-k)
                for l in range(d-k+1):
                    terms[off+2*l] += a*(-1)**l*comb(d-k, l)
    require(sum(bool(x) for x in terms) <= 2*d-2, "double root")
    for i in range(2*d-2):
        value = sum(x*comb(j, i) for j, x in enumerate(terms))
        if value:
            m = i-d
            require(2 <= m <= d-3 and m % 2 == 0, "variation order")
            return m, value*Q(-1, 2)**i
    raise ArithmeticError("zero variation")


def delayed():
    w = 15
    table = combination(w)
    s = profile(w, table)
    m, gamma = first_variation(w, s)
    print("s degree", len(s)-1, "m", m, "gamma", gamma)
    require(m == 2, "low-weight witness")
    for n in range(1, m+2):
        t = Transfer(w+n)
        for i in range(1, 2**n):
            unit = [0]*2**n
            unit[i] = 1
            cut = insert(unit, table, n, w)
            leading = i == 2**(n-1)
            c = project(t, cut, 0)
            require(c == (m*gamma if leading and n == m+1 else 0),
                    ("residual position", n, i, c))
            if n <= m:
                a = project(t, cut, 1)
                expect = -Q(3, 2)*(w+m)*gamma if leading and n == m else 0
                require(a == expect, ("residual first branch", n, i, a, expect))
    print("PASS: inserted word coefficients for positions and the first response.")


def chains():
    # Extra weight measured from 211*r. Continuing all three seeds on the
    # right by E increases weight by 3 and each degree by the same 2.
    triples = {
        27: ((1, 3, 2), (2, 2, 1), (3, 1, 0)),
        28: ((1, 5, 1), (1, 0, 4), (2, 4, 0)),
        29: ((2, 1, 2), (1, 2, 3), (3, 0, 1)),
    }
    for weight, choices in triples.items():
        degrees = set()
        for i, u, v in choices:
            require(i > 0 and min(u, v) >= 0 and 8*i+3*u+5*v == weight, "weight")
            degree = 4*i+2*u+4*v
            require(degree <= 2*((2*weight-6)//5), "degree bound")
            degrees.add(degree)
        require(len(degrees) == 3, "distinct degrees")
    print("PASS: three independent symbols at each starting offset.")


if __name__ == "__main__":
    chains()
    delayed()
