"""Five circular holes, two independent input distances, one product.

Python 3.11+, standard library only. Run:
    python -B verify_multiplier.py
    python -B verify_multiplier.py 9 3 5

The geometry is encoded as signed sums of exp(-depth*L). No tiny distance
is rounded to zero. The gate solver sees the geometry and board size only;
the product formula is checked afterwards. The global claim uses the
analytic tree, circle-mean and tie-break bounds, not a sampled PDE solve.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import ceil, factorial, floor


HALF = Q(1, 2)
QUARTER = Q(1, 4)
K = 16
B = Q(5, 16*K)
C0 = Q(1, 64*K)       # c = C0/H
L0 = 2**17            # L = L0 H^3
CAP = 1024            # |p_i| <= CAP H^2
ERR = 10**6           # Delta = ERR H^4 L q
NAMES = ("0", "B", "1", "2", "O")
ORIGIN, OUT = 0, 4
CORNERS = ((0, 0), *product((-1, 1), repeat=2))


def require(test, detail):
    if not test:
        raise ArithmeticError(detail)


def bounds(h):
    # exp(128 H) > (128 H)^24/24!; both majorants decrease for H >= 2.
    q = Q(factorial(24), (128*h)**24)
    return q, ERR*L0*h**7*q


def uniform_checks():
    """Worst-case inequalities for all H >= 2 and the whole tolerance box."""
    h = 2
    q, delta = bounds(h)
    # Also H^2*q and H^2*Delta decrease, as powers -22 and -15.
    require(q < Q(".001") and h*h*delta < Q(1, 10**20), "exponential tails")
    margin = C0/16  # actual normalized potential margin = margin/H^2
    require(2*h*h*delta < margin and margin/h**2 < Q(1, 12),
            "tree slack and root cuts")
    a = QUARTER-B/2
    u_lo, u_hi = Q(".0154"), Q(".0155")
    v_hi = Q(".004")
    d = Q(1, 16*h*h)
    # c*m < C0. Here u',v' include both independent setting errors.
    require(u_lo < (a-C0-C0*d)/(K-HALF) and
            (a+C0*d)/(K-HALF) < u_hi, "first input range")
    require((1+d)*max(C0/h, Q(1, 16*K)) < v_hi, "second input range")
    # n>0: v' / (C0/H^2) >= (H-1/(16H))/(H-1) > 1.
    # n=0: v'= (1+relative error)/(16K).
    require(Q(1, 16*h) < 1 and (1-d)/(16*K) > C0/h**2, "smallest v'")
    require(L0*C0 == 128 and
            min(Q(1, 3), B-u_hi, u_lo-v_hi, Q(1, 6)-B) > C0/h**2,
            "distance and radius hierarchy")
    require(1-3*q > QUARTER and 4*q < QUARTER, "disjoint complete collars")
    # log 8 < 3; width >= 128H-log 8 > 64H, L/(2*64H)=1024H^2.
    require(128*h-3 > 64*h and L0 == 2*64*CAP, "all period vectors")

    # Cauchy/mean estimates of five-adder.md with the left-hand second
    # center: its distance from 0 is >= (1-q)R rather than >= R.
    mass, norm = 5*CAP, 12000  # coefficients of H^2 and H^2 L
    require(2*mass+QUARTER < norm and Q(7, 6) < 2, "zero-period norm")
    require(1/(1-2*q) < 2 and 2/(1-2*q) < 4,
            "log variations, tree distances and left center")
    require(2*4*2*2 == 32 and 2*8 == 16, "primitive bounds")
    require(16*2+4*32*2 == 288 and 4*32*2 == 256, "mean errors")
    require(max(288*norm+2*mass, 256*norm, 4*mass) < ERR*h*h,
            "Delta and Delta*tau_2 coefficients")
    # G uses log(1+t) and -log(1-t); absolute weights in [t/2,2t].
    require(1/(1+q) > HALF and 1/(1-q) < 2, "signed logarithm weights")
    require(6*mass*h**4*q < margin, "model headroom incl. G")
    require(HALF-8*CAP*h*h*q > Q(1, 3) and
            2*delta < QUARTER and 3*delta < Q(1, 3), "last digit comparison")

    # At the proposed integer gates X1 = -a-K*u'. Reducing p1 by one
    # decreases X1 by u'. Check strict margins on both sides.
    require(a+K*u_hi < HALF-margin/h**2 and a > margin/h**2 and
            a+(K+1)*u_lo > HALF+margin/h**2, "first gate")
    # X2/v = -1/2 - [n=0]*c*m/v + xi/v + (mn-1/2)*dv/v,
    # xi=(K-1/2)*du. The zero case costs <1/4; errors <=1/16 each.
    require(16*K*C0 == QUARTER and
            HALF+QUARTER+Q(2, 16) == Q(7, 8) and
            HALF-Q(2, 16) == Q(3, 8), "second gate envelope")
    require(1-d-Q(7, 8) > Q(1, 16) and Q(7, 8)*v_hi < HALF-margin/h**2,
            "next integer exceeds second gate")
    # XO = -c*m + xi - (K+mn-1/2)*v', with mn*v <= C0 also for n=0.
    require((K-HALF)*(1-d)-Q(1, 16) > Q(1, 16) and
            C0*(1+d)+(K-HALF)*v_hi+C0*(1+d) < HALF-margin/h**2,
            "output headroom")
    require(K+h*h <= CAP*h*h, "reference periods")


@dataclass(frozen=True)
class Geometry:
    h: int
    radii: tuple   # depths, i.e. -log(radius)/L
    centers: tuple  # signed exponential sums (depth, coefficient)

    @property
    def length(self):
        return L0*self.h**3


def board(D, m, n, dx=0, dy=0):
    require(D >= 1 and 0 <= m <= D and 0 <= n <= D, "require D>=1, 0<=m,n<=D")
    require(abs(dx) <= 1 and abs(dy) <= 1, "tolerance rectangle")
    h = D+1
    c = C0/h
    u = (QUARTER-B/2-c*m)/(K-HALF)
    v = c/n if n else Q(1, 16*K)
    u += dx*c/(16*(K-HALF)*h)
    v += dy*v/(16*h*h)
    tb = Q(5, 6)
    r = tb+B
    base = ((HALF, 1),)
    return Geometry(h, (Q(1), Q(7, 6), r, r, r),
                    ((), base+((tb, 1),), base+((r-u, 1),),
                     base+((r-v, -1),), base))


def difference(first, second):
    terms = dict(first)
    for depth, coeff in second:
        terms[depth] = terms.get(depth, 0)-coeff
    return sorted((t, a) for t, a in terms.items() if a)


def hierarchy(g):
    """Derive matrix, priority order and signs from the actual centers."""
    step = Q(128*g.h, g.length)
    matrix = [[None]*5 for _ in NAMES]
    for i in range(5):
        matrix[i][i] = g.radii[i]
        for j in range(i):
            terms = difference(g.centers[i], g.centers[j])
            require(1 <= len(terms) <= 2 and all(abs(a) == 1 for _, a in terms),
                    "unexpected center difference")
            if len(terms) == 2:
                require(terms[1][0]-terms[0][0] >= step, "distance ratios")
            matrix[i][j] = matrix[j][i] = terms[0][0]

    signed = []
    for i in range(1, OUT):
        offsets = difference(g.centers[i], g.centers[OUT])
        require(len(offsets) == 1, "one offset per input or helper")
        t, direction = offsets[0]
        signed.append((t, i, direction))
    signed.sort()
    order = [ORIGIN]+[i for _, i, _ in signed]+[OUT]
    splits = [matrix[i][OUT] for i in order[:-1]]
    require(all(matrix[i][j] == splits[k] for k, i in enumerate(order[:-1])
                for j in order[k+1:]), "matrix is not a chain tree")
    require(all(y-x >= step for x, y in zip(splits, splits[1:])) and
            min(g.radii)-splits[-1] >= step, "nested distances and radii")
    require(2*splits[0]-splits[-1] >= step and
            g.radii[0] == 2*splits[0], "R <= q*tau_last")
    return matrix, order, splits, dict((i, sign) for _, i, sign in signed)


def half_range(lo, hi):
    return ceil(lo-HALF)+HALF, floor(hi-HALF)+HALF


def potentials(matrix, p):
    return tuple(sum(a*b for a, b in zip(row, p)) for row in matrix)


def solve(g, *, general_scale=False):
    """Infer signed greedy bounds. No input labels, products or target vector."""
    matrix, order, splits, directions = hierarchy(g)
    q, delta = bounds(g.h)
    width = HALF+2*delta/g.length
    cap = CAP*g.h**2
    t = splits[0]
    # Enumerate total and anchor half-odd flows allowed by their edge lengths.
    limit = width/t
    start, end = half_range(-limit, limit)
    first, last = half_range(-width/(g.radii[ORIGIN]-t), 0)
    viable = []
    for a, b in product(range(int(end-start)+1), range(int(last-first)+1)):
        total, isolated = start+a, first+b
        node = t*total
        leaf = node+(g.radii[ORIGIN]-t)*isolated
        next_node = node+(splits[1]-t)*(total-isolated)
        seen = [Q(0), node, leaf, next_node]
        if max(seen)-min(seen) <= width:
            viable.append((total, isolated, seen))
    require(len(viable) == 1, "root orientation not resolved")
    total, isolated, seen = viable[0]
    require(total == isolated and seen[2] == -HALF, "no net cluster charge")
    p = [None]*5
    p[ORIGIN] = isolated
    pending = total-isolated
    path = [None]*5
    path[ORIGIN] = seen[2]
    gates = []
    node = seen[-1]
    for k, i in enumerate(order[1:-1], 1):
        if k > 1:
            node += (splits[k]-splits[k-1])*pending
            seen.append(node)
        slope = g.radii[i]-splits[k]
        require(slope > 0 and max(seen)-min(seen) <= width, "invalid prefix")
        # All remaining leaves after this one contribute at most (4-k)*cap.
        lo = max(-cap, pending-(4-k)*cap, (max(seen)-width-node)/slope)
        hi = min(cap, pending+(4-k)*cap, (min(seen)+width-node)/slope)
        first, last = half_range(lo, hi)
        require(first-1 < lo <= first <= last <= hi < last+1,
                ("empty gate or invalid half-grid rounding", i))
        # Anchor gain is -p_i log(1+sign_i*tau_i).
        p[i] = first if directions[i] > 0 else last
        gates.append((i, first, last, p[i]))
        path[i] = node+slope*p[i]
        seen.append(path[i])
        pending -= p[i]
    p[OUT] = pending
    path[OUT] = node+(g.radii[OUT]-splits[-1])*pending
    require(max(map(abs, p)) <= cap and sum(p) == total and
            all((x-HALF).denominator == 1 for x in p), "period closure")
    values = potentials(matrix, p)
    require(values == tuple(path), "depth matrix vs independent path integrals")

    # Change one current in the preferred direction, balancing the last leaf.
    margin = C0/(16*g.h**(3 if general_scale else 2))
    require(all(-HALF+margin < x < -margin for x in values[1:]),
            "nonactive leaves too close to the budget")
    for k, i in enumerate(order[1:-1], 1):
        step = directions[i]
        alt = list(p)
        alt[i] -= step
        alt[OUT] += step
        other = potentials(matrix, alt)
        require(all(other[j] == values[j] for j in order[:k]) and
                (other[i] < -HALF-margin if step > 0 else other[i] > margin),
                ("next preferred integer not ruled out", i))
        require(p[i]*step < 0, "reference gain is not termwise positive")
    require(2*delta/g.length < margin and
            6*5*cap*q < g.length*margin and
            HALF-8*cap*q > Q(1, 3) > 3*delta and 2*delta < QUARTER,
            "physical feasibility and strict signed tie-break")
    return tuple(int(x+HALF) for x in p), gates, values, splits


def check_case(D, m, n):
    """Compare the independently recovered integers only after solving."""
    nominal = None
    for dx, dy in CORNERS:
        g = board(D, m, n, dx, dy)
        solution = solve(g)
        raw = solution[0]
        decoded = tuple(1-a for a in raw)
        if nominal is None:
            nominal = (g, solution)
        require(raw == nominal[1][0], ("corner changed windings", D, m, n, dx, dy))
        require(decoded == (1, 1, K, 1-K-m*n, m*n),
                ("multiplication mismatch", D, m, n, dx, dy, decoded))
    return nominal


def report(D, m, n):
    g, (raw, gates, values, splits) = check_case(D, m, n)
    decoded = tuple(1-a for a in raw)
    print(f"D={D}, m={m}, n={n}, H={g.h}, L={g.length}")
    print("Order:", NAMES)
    print("Positions: 0, R+d_B, R+d_1, R-d_2, R")
    print("Exact -log(radii):", tuple(str(g.length*t) for t in g.radii))
    print("Exact -log(R,d_B,d_1,d_2):", tuple(str(g.length*t) for t in splits))
    for i, first, last, chosen in gates:
        print(f"Gate {NAMES[i]}: p in [{first}, {last}] step 1 -> {chosen}")
    print("Normalized tree potentials:", tuple(map(str, values)))
    print("Windings:", raw, "or", decoded)
    print("Output (orientation n_0=1):", decoded[OUT])
    print("PASS: nominal setting and all four independent tolerance corners.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("inputs", nargs="*", type=int, metavar="integer",
                        help="optional D m n, D>=1 and 0<=m,n<=D")
    args = parser.parse_args()
    if len(args.inputs) not in (0, 3):
        parser.error("give three integers D m n or no arguments")
    if args.inputs:
        D, m, n = args.inputs
        if not (D >= 1 and 0 <= m <= D and 0 <= n <= D):
            parser.error("require D>=1 and 0<=m,n<=D")
    uniform_checks()
    print("PASS: uniform scalar bounds and signed priority inequalities.")
    if not args.inputs:
        for D in (1, 2, 9, 16, 10**6):
            axis = range(D+1) if D <= 16 else (0, 1, D//2, D-1, D)
            for m, n in product(axis, repeat=2):
                check_case(D, m, n)
            mode = "all" if D <= 16 else "sampled"
            count = len(axis)**2
            print(f"PASS: D={D}, {mode} {count} input pairs and {4*count} corners.")
    report(*(args.inputs or (9, 3, 5)))
    print("Conditional on the analytic comparison bounds; no PDE discretization.")


if __name__ == "__main__":
    main()
