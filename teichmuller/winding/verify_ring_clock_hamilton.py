"""Check the Hamiltonians of partial_3, partial_5 and their bracket over Q.

Independent variables are LEFT endpoint coefficients a=k_2, c=k_4, d=k_6,
etc., their y derivatives, and the momentum b.  See ring-clock-hamilton.md.
"""
from collections import defaultdict
from fractions import Fraction as Q
from math import factorial

from verify_ring_edge_depth_finite import lifted, require, small_bracket
from verify_ring_slope_more import check_universal, polynomials


class Jet(dict):
    """Rational differential polynomial. Monomials are sorted tuples of names."""

    def __init__(self, data=0):
        if isinstance(data, str):
            data = {(data,): Q(1)}
        if isinstance(data, (int, Q)):
            data = {(): Q(data)}
        super().__init__((key, value) for key, value in data.items() if value)

    def __add__(self, other):
        out = defaultdict(Q, self)
        for key, value in Jet(other).items():
            out[key] += value
        return Jet(out)

    __radd__ = __add__

    def __neg__(self):
        return Jet({key: -value for key, value in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        out = defaultdict(Q)
        other = Jet(other)
        for key, value in self.items():
            for term, factor in other.items():
                out[tuple(sorted(key + term))] += value * factor
        return Jet(out)

    __rmul__ = __mul__

    def __truediv__(self, divisor):
        return self * Q(1, divisor)

    def __pow__(self, n):
        result = Jet(1)
        for _ in range(n):
            result *= self
        return result

    def differential(self, rule):
        out = defaultdict(Q)
        for key, value in self.items():
            for i, name in enumerate(key):
                for term, factor in rule(name).items():
                    out[tuple(sorted(key[:i] + key[i+1:] + term))] += value * factor
        return Jet(out)

    def dy(self, n=1):
        def shift(name):
            return Jet() if name == "b" else Jet(name[0] + str(int(name[1:]) + 1))
        result = self
        for _ in range(n):
            result = result.differential(shift)
        return result

    def db(self, n=1):
        result = self
        for _ in range(n):
            result = result.differential(lambda name: Jet(int(name == "b")))
        return result

    def vary(self, changes):
        return self.differential(lambda name: Jet() if name == "b" else
                                 changes[name[0]].dy(int(name[1:])))

    def reflect(self):
        return Jet({key: (-1)**key.count("b") * v for key, v in self.items()})


a, b, c, d = map(Jet, ("a0", "b", "c0", "d0"))
even = {2: a, 4: c, 6: d, 8: Jet("e0"), 10: Jet("f0")}


def formulas():
    first = -b**3/3 - 2*a*b + 3*a.dy()/2
    second = (-b**5/5 - 4*a*b**3 + 5*a.dy()*b**2/2
              - (8*a**2 + 9*a.dy(2)/4 + 4*c)*b
              + 20*a*a.dy() + 5*a.dy(3)/6 + 5*c.dy()/2)
    bracket = (2*a.dy()*b**5 - a.dy(2)*b**4
               + (47*a.dy(3)/12 - 40*a*a.dy())*b**3
               + (18*a*a.dy(2) + 15*a.dy()**2 - 15*a.dy(4)/8)*b**2
               + (120*a**2*a.dy() - 65*a*a.dy(3)/3 - 117*a.dy()*a.dy(2)
                  + 24*a*c.dy() - 16*a.dy()*c + 43*a.dy(5)/48
                  - 41*c.dy(3)/12 - 2*d.dy())*b
               - 28*a**2*a.dy(2) - 40*a*a.dy()**2 + 23*a*a.dy(4)/4
               + 1429*a.dy()*a.dy(3)/24 + 111*a.dy(2)**2/2
               - 12*a*c.dy(2) - 9*a.dy()*c.dy() + 4*a.dy(2)*c
               - 211*a.dy(6)/720 + 41*c.dy(4)/24 + d.dy(2))
    return first, second, bracket


def kernel():
    """Use K(y,y+h)=K(y+h,y) to recover each odd left coefficient."""
    coeff = [Jet(), Jet()]
    for j in range(2, 11):
        if j in even:
            coeff.append(even[j])
        else:
            coeff.append(sum(((-1)**i * coeff[i].dy(j-i)/factorial(j-i)
                              for i in range(2, j)), Jet()) / 2)
    for j in range(2, 11):
        require(coeff[j] == sum(((-1)**i * coeff[i].dy(j-i)/factorial(j-i)
                                 for i in range(2, j+1)), Jet()), ("symmetry", j))
    return coeff


def convolution(left, right, order):
    return sum((left[j]*right[order-j] for j in range(order+1)), Jet())


def substitution(coeff):
    """Powers of h=Hy-y and beta=Hb-b in s=1/x, through weight eight."""
    def blank():
        rows = [[Jet() for _ in range(9)] for _ in range(9)]
        rows[0][0] = Jet(1)
        return rows
    step, beta = blank(), blank()
    for r in range(1, 9):
        step[1][r] = Jet(int(r == 1)) - b*step[1][r-1]
        for j in range(2, r):
            step[1][r] += (j*coeff[j] - coeff[j-1].dy())*step[j][r-1]
        for j in range(2, r+1):
            step[j][r] = convolution(step[1], step[j-1], r)
            beta[1][r] += coeff[j].dy()*step[j][r]
        for j in range(2, r//2+1):
            beta[j][r] = convolution(beta[1], beta[j-1], r)
    return step, beta


def read(word_table, powers):
    """Apply each word right-to-left to y and b by ordinary Taylor expansion."""
    step, beta = powers

    def apply(order, value):
        return sum((value.dy(i).db(j) * convolution(step[i], beta[j], order)
                    / (factorial(i)*factorial(j))
                    for i in range(order+1) for j in range((order-i)//2+1)), Jet())

    def coordinate(base):
        total = Jet()
        for word, scalar in word_table.items():
            value = base[1][word[-1]]
            for letter in reversed(word[:-1]):
                value = apply(letter, value)
            total += scalar*value
        return total
    return coordinate(step), coordinate(beta)


def check_cuts(coeff, hamiltonians):
    powers = substitution(coeff)
    for weight, scale, table, expected in zip(
            (3, 5, 8), (3, 18, 18),
            ([3*x for x in lifted(3)], lifted(5), small_bracket(3, 5)),
            hamiltonians):
        # polynomials already includes the weight-three gauge at scale 3.
        left, right = polynomials(weight, table)
        if weight == 5:
            for side in left, right:
                side[0][(1,)*5] += Q(scale, 5)
        check_universal(weight, left, right)
        for side, generator in ((left, expected), (right, -expected.reflect())):
            y_part, b_part = read(side[0], powers)
            require(y_part == -scale*generator.db(), ("y", weight))
            require(b_part == scale*generator.dy(), ("b", weight))
        print("PASS: both endpoints on both coordinates at weight", weight)


def endpoint_sum(generator, coeff, order):
    """Laurent coefficients of S(y,K_y)+S(y+h,K_y') through h^order."""
    result = defaultdict(Jet)
    degree = max(key.count("b") for key in generator)
    # Use h*K_y and h*K_y' as regular series. Power j shifts exponents by -j.
    limit = degree + order
    require(limit < len(coeff), ("jet truncation", limit))
    for sign in (-1, 1):
        momentum = [Jet(sign)] + [sign*j*coeff[j] for j in range(1, limit+1)]
        if sign < 0:
            for j in range(1, limit+1):
                momentum[j] += coeff[j-1].dy()
        power = [Jet(1)] + [Jet() for _ in range(limit)]
        for j in range(degree+1):
            term = Jet({tuple(x for x in key if x != "b"): v
                        for key, v in generator.items() if key.count("b") == j})
            if j:
                power = [convolution(power, momentum, r) for r in range(limit+1)]
            for r in range(order+j+1):
                for t in range((order+j-r if sign > 0 else 0)+1):
                    result[r+t-j] += power[r]*term.dy(t)/factorial(t)
    for r in range(-degree, 2):
        require(not result[r], ("normalization", r, result[r]))
    return result


def check_variation(coeff, hamiltonians):
    first, second, bracket = hamiltonians
    ve = endpoint_sum(first, coeff, 6)
    vf = endpoint_sum(second, coeff, 4)
    va = endpoint_sum(bracket, coeff, 2)
    require(ve[2] == -10*a*a.dy() + 5*a.dy(3)/12 - c.dy(), "V_E k_2")
    require(ve[4] == (-4*a**2*a.dy() - 2*a*a.dy(3)/3 - 6*a*c.dy()
                      - 2*a.dy()*a.dy(2) - 16*a.dy()*c + 11*a.dy(5)/240
                      - d.dy()), "V_E k_4")
    require(vf[2] == (-140*a**2*a.dy() + 23*a*a.dy(3)/6 - 28*a*c.dy()
                      + 59*a.dy()*a.dy(2)/4 - 28*a.dy()*c
                      + 9*a.dy(5)/80 + 7*c.dy(3)/12 - d.dy()), "V_F k_2")
    change_e = {"a": ve[2], "c": ve[4], "d": ve[6]}
    change_f = {"a": vf[2], "c": vf[4]}
    poisson = second.dy()*first.db() - second.db()*first.dy()
    require(bracket == first.vary(change_f) - second.vary(change_e) + poisson,
            "Hamiltonian bracket, including the integration constant")
    require(va[2] == ve[2].vary(change_f) - vf[2].vary(change_e),
            "reverse order on k_2")
    print("PASS: normalization, kernel variations, bracket and reversed action on k_2.")


if __name__ == "__main__":
    coefficients = kernel()
    fields = formulas()
    check_cuts(coefficients, fields)
    check_variation(coefficients, fields)
