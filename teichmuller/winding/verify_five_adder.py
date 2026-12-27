"""Rational checks for five-adder.md. Python 3.11+, standard library.

python -B verify_five_adder.py             # uniform constants and finite checks
python -B verify_five_adder.py 10 3 7      # board D=10, inputs 3 and 7

All lengths are specified by negative logarithms. No tiny geometric length is
rounded to zero. The analytic estimates, not sampling, justify the exclusion
of all other period vectors. This is not a numerical Dirichlet solver.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import ceil, factorial, floor


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


HALF = Q(1, 2)
QUARTER = Q(1, 4)
TB = Q(5, 6)
ORDER = ("0", "B", "1", "2", "O")
SMALL = Q(1, 10**4)
ERROR_FACTOR = 10**6


def uniform_checks():
    """Check worst cases using 1/M, H/M, H^2/M <= SMALL, H >= 1."""
    e = SMALL
    # M*w, M*v1, and the lower bound on M^2*v2/H.
    require(HALF-(4+e)*e > Q(".49"), "w lower bound")
    require((1-e)/4 > Q(1, 5), "v1 lower bound")
    require(2-HALF/2 == Q(7, 4), "v2 shift")
    # Multiply each depth separation in (4) by M. The goal is >=1/(4M).
    require(min(Q(1, 3)/e, HALF-QUARTER, Q(1, 5)-2*e,
                Q(1, 6)/e-HALF, Q(1, 3)/e-HALF) >= e/4,
            "large scale ratios")
    require(Q(7, 4)-Q(3, 2) == QUARTER, "output clearance")
    require(TB+e < 1 and Q(7, 6) < 2, "logarithmic radius bound")
    # q <= C/M^9 follows from exp(100 M) >= (100 M)^9 / 9!.
    c = Q(factorial(9), 100**9)
    q = c * e**9
    m2q = c * e**7
    delta_m = ERROR_FACTOR*400*c*e**3
    require(q < Q(".001") and delta_m < Q(1, 10**8), "small exponent errors")
    require(1-q-2*q > 0 and 3*q < QUARTER, "disjointness")
    require(1-q-2*q > QUARTER and 2*q < QUARTER, "complete small annuli")
    # log 8 < 3 since exp(1) > 2. The log width is at least 100M-log 8.
    require(100-3*e > 80 and Q(400, 2*80) < 3, "all period vectors")
    require(15*2+QUARTER < 31, "norm of zero-period remainder")
    require(15/(1-2*q) < 30 and 15*2/(1-2*q) < 60 and
            15/(1-q) < 30, "model oscillations and tree logs")
    # 2r*(4A/r)*2r/(s*(s-2r)) <= 32Ar/s^2 if s>=4r.
    require(2*4*2*2 == 32 and 2*8 == 16, "Cauchy estimates")
    require(16*2+4*32*2 == 288 and 4*32 == 128, "mean estimates")
    require(max(288*31+30, 128*31, 60) < ERROR_FACTOR, "Delta coefficients")
    # For L>=1, 2 Delta/L < (1/20)/M. All cuts need strict inequalities.
    margin = Q(1, 20)
    require(2*delta_m < margin and margin*e < Q(1, 12), "root and B cuts")
    require(Q(1, 5)-Q(1, 8) > margin, "first integer excluded")
    require(QUARTER-2*e > Q(".2") and QUARTER+e/8 < Q(".3"),
            "second gate input dependence")
    require(Q(".49")-Q(".3") > margin, "second integer excluded")
    require(Q(3, 8)+2*(1+e)-3 < -HALF and
            (2+2*e+e/2)*Q(3, 2) < Q("3.001") and
            4*e+margin*e < HALF, "output headroom")
    require(90*c*e**6 < margin, "90 M^2 q < L/(20 M)")
    require(2*delta_m*e < QUARTER and HALF-12*m2q > Q(1, 3) and
            Q(1, 3)-3*delta_m*e > 0, "last digit strictly beats the remainder")


@dataclass(frozen=True)
class Board:
    D: int
    M: Q
    L: Q
    b: Q
    nominal: Q
    vO: Q
    w: Q

    @classmethod
    def build(cls, D):
        require(isinstance(D, int) and D >= 1, "D must be a positive integer")
        H = D+1
        M = 10**4*H**2+HALF
        b = HALF/M
        nominal = 2*H/M**2
        vO = Q(3, 2)*H/M**2
        w = (HALF-(2*M+HALF)*nominal)/M
        require(max(1/M, H/M, H**2/M) <= SMALL, "size envelope")
        require(Q(".49") < M*w < HALF and w+nominal < b, "data depths")
        return cls(D, M, 400*M**3, b, nominal, vO, w)

    def knob_one(self, m):
        require(isinstance(m, int) and 0 <= m <= self.D, "m outside board")
        return (self.M+HALF)/(4*self.M*(self.M+m+HALF))

    def knob_two(self, n):
        require(isinstance(n, int) and 0 <= n <= self.D, "n outside board")
        return (HALF-(self.M+n)*self.w)/(2*self.M+n+HALF)

    def radii(self):
        """Depths, i.e. -log(radius)/L, in ORDER. No dependence on inputs."""
        return (Q(1), Q(7, 6), TB+self.b, TB+self.b+self.w, TB+self.b-self.vO)

    def certified_small_errors(self):
        """Return rational majorants for q and Delta (never calculate exp(-L))."""
        q = Q(factorial(9))/(100*self.M)**9
        delta = ERROR_FACTOR*self.M**2*self.L*q
        require(q < Q(".001") and self.M*delta < Q(1, 10**8), "certificate")
        require(90*self.M**2*q < self.L/(20*self.M), "headroom vs model")
        require(HALF-12*self.M**2*q > Q(1, 3) > 3*delta, "ordering")
        return q, delta


def matrix_potentials(depth, splits, p):
    """One computation: pairwise logarithmic depth matrix, including self logs."""
    return tuple(sum(p[j]*(depth[i] if i == j else splits[min(i, j)])
                     for j in range(5)) for i in range(5))


def path_potentials(depth, splits, p):
    """Independent computation: flow conservation along the four junctions."""
    node, previous, flow = Q(0), Q(0), sum(p)
    values = []
    for i, t in enumerate(splits):
        node += (t-previous)*flow
        values.append(node+(depth[i]-t)*p[i])
        flow -= p[i]
        previous = t
    values.append(node+(depth[4]-previous)*flow)
    return tuple(values)


def gate_certificate(board, splits):
    """Find the lexicographic lower bound without using the claimed windings.

    Each projected interval includes *every* possible completion of that
    prefix whose exact error is <= L/4. The proof separately verifies that
    the greedy lower bound is feasible in the actual punctured disk.
    """
    _, delta = board.certified_small_errors()
    slack = 2*delta/board.L
    width = HALF+slack
    cap = 3*board.M**2
    raw_count = (2*floor(cap+HALF))**5
    # At t0 both the incoming and the isolated leaf flow are half-integers.
    total_bound = width/splits[0]
    isolated_bound = width/(board.radii()[0]-splits[0])
    require(HALF <= total_bound < 3*HALF and HALF <= isolated_bound < 3*HALF,
            "initial half-integer windows")
    p = [-HALF]  # one orientation; negation gives the complementary family
    totals = [s for s in (-HALF, HALF)
              if abs(s*splits[0]+(s-p[0])*(splits[1]-splits[0])) <= width]
    require(len(totals) == 1, "unresolved total")
    total = totals[0]
    require(splits[0]*total+(board.radii()[0]-splits[0])*p[0] == -HALF,
            "root and isolated leaf set the window")
    gates = []
    for i in (1, 2, 3):
        # X_i = offset + slope*p_i, independent of all later choices.
        pending = total-sum(p)
        offset = sum(splits[k]*p[k] for k in range(i))+splits[i]*pending
        slope = board.radii()[i]-splits[i]
        require(slope > 0, "nonpositive terminal depth")
        lower = max(-cap, pending-(4-i)*cap, (-width-offset)/slope)
        upper = min(cap, pending+(4-i)*cap, (slack-offset)/slope)
        first = ceil(lower-HALF)+HALF
        last = floor(upper-HALF)+HALF
        require(first <= last and first-1 < lower <= first and last <= upper < last+1,
                ("empty gate or rounding error", i))
        gates.append((ORDER[i],first,last,int(last-first+1)))
        p.append(first)
    p.append(total-sum(p))
    require(abs(p[-1]) <= cap and (p[-1]-HALF).denominator == 1, "output period")
    return tuple(p), raw_count, gates


def check_input(board, m, n):
    M = board.M
    H = board.D+1
    v1 = board.knob_one(m)
    v2 = board.knob_two(n)
    require(Q(1, 5) <= M*v1 <= QUARTER and
            Q(7, 4)*H <= M**2*v2 <= 2*H, "knob distances")
    require(v2 == board.nominal-n*(board.w+board.nominal)/(2*M+n+HALF),
            "independent second knob")
    depth = board.radii()
    splits = (HALF, TB, TB+board.b-v1, TB+board.b-v2)
    # Every physical ratio in (4) is a length ratio, not a difference of floats.
    ratios = [TB-HALF, splits[2]-TB, splits[3]-splits[2]]
    ratios += [v-splits[3] for v in depth]
    require(board.L * min(ratios) >= 100*M, "hierarchy: all ratios <= q")
    require(2*HALF-splits[3] == depth[0]-splits[3], "R/tau2 = r0/d2")
    p = (-HALF, -HALF, -M-m, -M-n, 2*M+m+n+HALF)
    greedy, _, _ = gate_certificate(board, splits)
    require(greedy == p, ("lexicographic mismatch", greedy, p))
    require(sum(p[1:]) == 0 and max(map(abs,p)) <= 3*M**2, "reference budget")
    windings = tuple(v+HALF for v in p)
    require(all(v.denominator == 1 for v in windings), "integer periods")
    require(max(windings[4],1-windings[4])-(2*M+1) == m+n, "sum")

    def evaluate(vector):
        values = matrix_potentials(depth, splits, vector)
        require(values == path_potentials(depth, splits, vector), "two tree evaluations")
        return values

    values = evaluate(p)
    require(values[0] == -HALF and values[1] == Q(-5, 12), "root and helper")
    require(values[2] == -HALF + 1/(8*M), "first gate")
    require(values[3] == -HALF+1/(4*M)+(1/(4*M)-v1)/2-m*v2, "second gate")
    require(Q(".2") < M*(values[3]+HALF) < Q(".3"), "second gate margin")
    require(-4*H < M*values[4] < -HALF*H, "output margin")
    margin = 1/(20*M)
    require(all(-HALF+margin <= x <= -margin for x in values[1:]), "nonactive leaves")

    # Decreasing one current by another whole unit forces this leaf outside
    # the allowed interval. Compensate at O without changing earlier gates.
    for i in (1, 2, 3):
        alt = list(p)
        alt[i] -= 1
        alt[4] += 1
        competitor = evaluate(alt)
        require(competitor[:i] == values[:i] and competitor[i] < -HALF-margin,
                ("adjacent lower integer not excluded", i))
    return splits, tuple(map(int,windings)), values


def example(D, m, n):
    board = Board.build(D)
    q, delta = board.certified_small_errors()
    splits, windings, values = check_input(board,m,n)
    print(f"D={D}, m={m}, n={n}, M={board.M}, L={board.L}")
    print("ORDER:", ORDER)
    print("Exact -log(radius):", tuple(str(board.L*x) for x in board.radii()))
    print("Exact -log(R,d_B,d_1,d_2), respectively:",
          tuple(str(board.L*x) for x in splits))
    print("Positions: 0, R+d_B, R+d_1, R+exp(i*pi/3)*d_2, R")
    _, raw_count, gates = gate_certificate(board, splits)
    print("Upper bound on in-budget vectors before orientation:", raw_count)
    for name, first, last, size in gates:
        print(f"  Gate {name}: p in [{first}, {last}] step 1; {size} projected choices")
    print("Normalized reference potentials:", tuple(map(str,values)))
    print("Optimal windings:", windings, "or", tuple(1-x for x in windings))
    print("Readout:", max(windings[-1],1-windings[-1])-int(2*board.M+1))
    print("q upper:", q, "Delta upper:", delta)
    print("In-budget 2*(E_other-E_ref)/tau2 lower:", Q(1,3)-3*delta)


def input_tolerance():
    """Uniform inequalities in section 7 and all extreme settings on the demo board."""
    e = SMALL
    require((1-e)/4-e/16 > Q(".2499") and QUARTER+e/16 < Q(".2501")
            and 2*e+e/16 < Q(".00021") and HALF-Q(1,16) >= Q(7,16),
            "separation under simultaneous perturbations")
    require((1+2*e)/16 < Q(".063") and (3+4*e)/16 < Q(".188")
            and (2+2*e)/16 < Q(".126"), "potential increments")
    require(QUARTER-2*e >= Q(".2498") and QUARTER+e/8 <= Q(".2500125"),
            "unperturbed second gate")
    slack = Q(1,20)
    require(min(Q(".125")-Q(".063"), Q(".2498")-Q(".188"),
                Q(".2499")-Q(".188"), Q(".49")-Q(".439"),
                1-Q(".126")) > slack and (4+Q(".126")+slack)*e < HALF,
            "strict margins")
    board = Board.build(9)
    M = board.M
    cap = 1/(16*M**2)
    for m,n in product(range(10),repeat=2):
        s,expected,_ = check_input(board,m,n)
        for dx,dy in product((-cap,cap),repeat=2):
            split = s[:2]+(s[2]-dx,s[3]-dy)
            chosen,_,_ = gate_certificate(board,split)
            require(tuple(p+HALF for p in chosen)==expected,("perturbed gates",m,n))
            vals = matrix_potentials(board.radii(),split,chosen)
            require(all(-HALF+slack/M < x < -slack/M for x in vals[1:]),
                    "perturbed nonactive leaves")
            for k in (2,3):
                require(vals[k]-board.radii()[k]+split[k] < -HALF-slack/M, "next label")
    print("PASS: uniform tolerance bounds and all 400 perturbed corners at D=9.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", type=int, nargs="*", metavar="integer",
                        help="optional: D m n, all integers with 0 <= m,n <= D")
    args = parser.parse_args()
    if len(args.data) not in (0, 3):
        parser.error("give either no arguments or all three of D m n")
    uniform_checks()
    print("PASS: uniform rational implications of the analytic bounds.")
    if args.data:
        example(*args.data)
        return
    input_tolerance()
    for D in (1, 2, 7, 10, 32, 10**6):
        board = Board.build(D)
        board.certified_small_errors()
        axis = range(D+1) if D <= 32 else (0, 1, D//2, D-1, D)
        for m,n in product(axis,repeat=2):
            check_input(board,m,n)
        label = "exhaustive inputs" if D <= 32 else "sample inputs"
        print(f"PASS: D={D}, {len(axis)**2} {label}, both tree checks and margins.")
    example(10,3,7)
    print("The proof for all competing winding vectors is in five-adder.md.")


if __name__ == "__main__":
    main()
