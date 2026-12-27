"""Three-dimensional diagonal Euclidean prices. Python 3.10+, standard library.

Input: a headerless 3-by-3 CSV, with positive integers, decimals or fractions.
Entry a_ij multiplies x_j**2 INSIDE sqrt. The default example is asymmetric.
Decimal rounding proposes aspect ratios; integer enclosures certify all bounds.
"""

import argparse
import csv
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from math import isqrt


DEMO = ((1, 9, 4), (1, 4, 16), (9, 1, 1))
SCALE = 10**48


def ceildiv(a, b):
    return -(-a // b)


class Interval:
    """Signed enclosure [low, high] / SCALE with integer endpoints."""
    __slots__ = ("low", "high")

    def __init__(self, low=0, high=0):
        if low > high:
            raise ArithmeticError("invalid interval")
        self.low, self.high = low, high

    def __add__(self, other):
        return Interval(self.low+other.low, self.high+other.high)

    def __sub__(self, other):
        return Interval(self.low-other.high, self.high-other.low)

    def __mul__(self, other):
        if isinstance(other, int):
            a, b = other*self.low, other*self.high
            return Interval(min(a, b), max(a, b))
        corners = [a*b for a in (self.low, self.high)
                   for b in (other.low, other.high)]
        return Interval(min(corners)//SCALE, ceildiv(max(corners), SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, int) and other > 0:
            return Interval(self.low//other, ceildiv(self.high, other))
        if not isinstance(other, Interval) or other.low <= 0:
            raise ArithmeticError("unresolved positive denominator")
        return self*Interval(SCALE*SCALE//other.high, ceildiv(SCALE*SCALE, other.low))

    def mid(self):
        return Q(self.low+self.high, 2*SCALE)

    def magnitude(self):
        return max(-self.low, self.high)


def enclose(x):
    x = Q(x)*SCALE
    return Interval(x.numerator//x.denominator, ceildiv(x.numerator, x.denominator))


def root(x):
    x = Q(x)*SCALE*SCALE
    r = isqrt(x.numerator//x.denominator)
    return Interval(r, r+int(r*r != x))


def series(u, v, alternating):
    """atan or atanh of u/v in [0,1/2]. Tail <= 4/3 times first omitted power."""
    if not 0 <= 2*u <= v or v <= 0:
        raise ArithmeticError("series outside its domain")
    base = enclose(Q(u, v))
    square = base*base
    power = base
    result, j = Interval(), 0
    while power.high > 2:
        term = power/(2*j+1)
        result = result-term if alternating and j % 2 else result+term
        power = power*square
        j += 1
    return result + Interval(-2*power.high, 2*power.high)


def angle(x, quarter_pi):
    def evaluate(u, v):
        if u > v:
            return 2*quarter_pi-evaluate(v, u)
        if 2*u > v:
            return quarter_pi-series(v-u, v+u, True)
        return series(u, v, True)
    return Interval(evaluate(x.low, SCALE).low, evaluate(x.high, SCALE).high)


def logarithm(x, log_two):
    """log(x), x>=1. Split off powers of two before the atanh expansion."""
    def evaluate(raw):
        if raw < SCALE:
            raise ArithmeticError("log argument below one")
        k = raw.bit_length()-SCALE.bit_length()
        if raw < SCALE << k:
            k -= 1
        base = SCALE << k
        return k*log_two + 2*series(raw-base, raw+base, False)
    return Interval(evaluate(x.low).low, evaluate(x.high).high)


def edge(d, e, log_two):
    """Means of sqrt(d+e*x*x) and its reciprocal for 0<=x<=1."""
    inverse = logarithm(root(e/d)+root(1+e/d), log_two)/root(e)
    return (root(d+e)+enclose(d)*inverse)/2, inverse


def face(a, b, c, log_two, quarter_pi):
    """Return I, two logarithmic gradient entries, three Hessian entries."""
    edge_x, inv_x = edge(a+b, c, log_two)
    edge_y, inv_y = edge(a+c, b, log_two)
    correction = root(a/(b*c))*angle(root(b*c/(a*(a+b+c))), quarter_pi)
    integral = (edge_x+edge_y+enclose(a)*(inv_x+inv_y-correction))/3
    qx, qy = edge_x-integral, edge_y-integral
    hxy = root(a+b+c)-edge_x-qy
    return integral, qx, qy, enclose(b)*inv_x-qx, hxy, enclose(c)*inv_y-qy


def evaluate(matrix, ratios, constants):
    total, gradient, currents = Interval(), [Interval() for _ in range(3)], []
    hessian = [[Interval() for _ in range(2)] for _ in range(2)]
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        a = matrix[i][i]
        b = matrix[i][j]*(ratios[j]/ratios[i])**2
        c = matrix[i][k]*(ratios[k]/ratios[i])**2
        value, qx, qy, hxx, hxy, hyy = face(a, b, c, *constants)
        total = total+value
        currents.extend((qx, qy))
        gradient[i] = gradient[i]-qx-qy
        gradient[j] = gradient[j]+qx
        gradient[k] = gradient[k]+qy
        # Fix t_0=0; project the Hessian in (t_j-t_i, t_k-t_i) back to t_1,t_2.
        directions = [(int(j == z)-int(i == z), int(k == z)-int(i == z))
                      for z in (1, 2)]
        for p, (u, v) in enumerate(directions):
            for r, (x, y) in enumerate(directions):
                entry = (u*x)*hxx + (v*y)*hyy + (u*y+v*x)*hxy
                hessian[p][r] = hessian[p][r]+entry
    return total, gradient, hessian, min(q.low for q in currents)


def rounded(value, precision):
    """Proposal only. Reinterpret the resulting finite decimal as an exact input."""
    with localcontext() as ctx:
        ctx.prec = precision
        return Q(Decimal(value.numerator)/Decimal(value.denominator))


def newton_proposal(gradient, hessian):
    u, v = gradient[1].mid(), gradient[2].mid()
    a, b, c = hessian[0][0].mid(), hessian[0][1].mid(), hessian[1][1].mid()
    det = a*c-b*b
    if det <= 0 or a <= 0:
        raise ArithmeticError("inconclusive Newton direction")
    return (b*v-c*u)/det, (b*u-a*v)/det


def cube_root(x):
    """Cube root of a nonnegative rational; exact bisection on the common grid."""
    scaled = x*SCALE**3
    low, high = 0, 1 << ((scaled.numerator.bit_length()+2)//3)
    while low+1 < high:
        mid = (low+high)//2
        if mid**3 <= scaled:
            low = mid
        else:
            high = mid
    return Interval(low, low+int(low**3 != scaled))


def positive_bounds(value, error):
    """Convert a log error into multiplicative bounds without exponentials."""
    if error >= 1:
        raise ArithmeticError("aspect interval unresolved")
    return Q(value.low, SCALE)*(1-error), Q(value.high, SCALE)/(1-error)


def solve(coefficients, volume=8, digits=12):
    global SCALE
    matrix = [[Q(x) for x in row] for row in coefficients]
    volume = Q(volume)
    if len(matrix) != 3 or any(len(row) != 3 for row in matrix):
        raise ValueError("expected a 3 by 3 matrix")
    values = [x for row in matrix for x in row]
    if min(values) <= 0 or volume <= 0 or digits < 1:
        raise ValueError("all entries, volume and precision must be positive")
    # Allow for widely differing coefficients, volume and aspect ratios.
    size = max(abs(x.numerator.bit_length()-x.denominator.bit_length())
               for x in values+[volume])
    guard = 20 + (size*30103)//100000
    precision = digits+guard
    SCALE = 10**(2*precision+10)
    constants = 2*series(1, 3, False), 4*series(1, 5, True)-series(1, 239, True)
    ratios = [Q(1)]*3
    start = evaluate(matrix, ratios, constants)
    current = start
    # The iteration never certifies on the basis of step length or convergence.
    for iteration in range(50+4*precision):
        total, gradient, hessian, floor = current
        squared = sum(g.magnitude()**2 for g in gradient)
        if floor > 0:
            radius = Q(isqrt(squared)+1, 3*floor)
            lower = Q(total.low, SCALE)-Q(squared, 12*floor*SCALE)
            upper = Q(total.high, SCALE)
            if (radius < Q(1, 10**(digits+3)) and
                    upper-lower < upper/10**(digits+3)):
                pair_error = 2*radius
                sizes = [cube_root(volume*s**3/(8*ratios[1]*ratios[2]))
                         for s in ratios]
                return {
                    "iterations": iteration,
                    "proposal": ratios,
                    "price": (lower, upper),
                    "cube": (Q(start[0].low, SCALE), Q(start[0].high, SCALE)),
                    "gradient_bound": Q(isqrt(squared)+1, SCALE),
                    "current_floor": Q(floor, SCALE),
                    "ratios": [(Q(1), Q(1))]+[
                        positive_bounds(enclose(s), pair_error) for s in ratios[1:]],
                    "half_sides": [positive_bounds(x, radius) for x in sizes],
                    "volume": volume,
                }
        x, y = newton_proposal(gradient, hessian)
        step = Q(1)/max(1, abs(x), abs(y))
        for _ in range(4*precision):
            # A positive first-order approximation to exp(step*d).
            trial = [Q(1)]
            for s, d in zip(ratios[1:], (x, y)):
                factor = 1+step*d if d >= 0 else 1/(1-step*d)
                trial.append(rounded(s*factor, precision))
            candidate = evaluate(matrix, trial, constants)
            if candidate[0].high < total.low:
                current, ratios = candidate, trial
                break
            step /= 2
        else:
            raise ArithmeticError("decrease not certified; no optimality claim")
    raise ArithmeticError("iteration safeguard reached; no optimality claim")


def outward(value, digits, upper=False):
    q = value*10**digits
    a = ceildiv(q.numerator, q.denominator) if upper else q.numerator//q.denominator
    sign = "-" if a < 0 else ""
    a = abs(a)
    return f"{sign}{a//10**digits}.{a%10**digits:0{digits}d}"


def display(bounds, digits):
    return f"[{outward(bounds[0], digits)}, {outward(bounds[1], digits, True)}]"


def self_test():
    symmetric = solve([[1]*3 for _ in range(3)])
    a, b = symmetric["price"]
    if not (Q("3.842367825820") < a < b < Q("3.842367825821")):
        raise ArithmeticError("symmetric benchmark failed")
    for lo, hi in symmetric["half_sides"]:
        if not lo <= 1 <= hi:
            raise ArithmeticError("unit cube aspect failed")
    # Conjugate all coordinates by factors (1,3,5); the optimal ratios must
    # transform by those factors and the optimal price must stay unchanged.
    source = solve(DEMO)
    scales = [1, 3, 5]
    conjugated = [[x*Q(scales[i], scales[j])**2 for j, x in enumerate(row)]
                  for i, row in enumerate(DEMO)]
    target = solve(conjugated)
    if not source["price"][1] < source["cube"][0]:
        raise ArithmeticError("asymmetric example does not beat the cube")
    for (a, b), (c, d), r in zip(source["ratios"]+[source["price"]],
                                target["ratios"]+[target["price"]], scales+[1]):
        if not a*r <= d or not c <= b*r:
            raise ArithmeticError("change-of-variables benchmark failed")
    print("PASS: unit weights, non-cubical optimum, diagonal conjugation")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("csv_file", nargs="?", help="3 by 3, no header")
    parser.add_argument("--digits", type=int, default=12)
    parser.add_argument("--volume", default="8", help="fixed volume, default 8")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    try:
        if args.self_test:
            self_test()
            return
        matrix = DEMO
        if args.csv_file:
            with open(args.csv_file, encoding="utf-8-sig", newline="") as stream:
                matrix = [[x.strip() for x in row] for row in csv.reader(stream) if row]
        result = solve(matrix, args.volume, args.digits)
    except (ValueError, ArithmeticError, OSError) as exc:
        parser.error(str(exc))
    print("Volume:", result["volume"], "  Newton steps:", result["iterations"])
    print("Tested proportions (exact fractions):", *(str(x) for x in result["proposal"]))
    print("Min current >=", outward(result["current_floor"], args.digits))
    print("Gradient norm <=", outward(result["gradient_bound"], args.digits+4, True))
    print("Unit price of cube:", display(result["cube"], args.digits))
    print("Minimum box unit price:", display(result["price"], args.digits))
    for i in range(3):
        print(f"s{i+1}/s1:", display(result["ratios"][i], args.digits),
              "  optimal half-side:", display(result["half_sides"][i], args.digits))


if __name__ == "__main__":
    main()
