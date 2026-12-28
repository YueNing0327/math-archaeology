"""Rational certificates for a 13-hole cascade, Python 3.11+, standard library.

python -B verify_cascade.py               # all sixteen rows
python -B verify_cascade.py 1 1 0 1       # also show every gate of this row

A center is a short signed sum of exp(-L*t); a radius is stored by its
depth t. The period solver receives geometry, not the Boolean inputs,
thresholds or target periods. All inequalities refer to the analytic
circle-mean / tree estimates, not a floating point Dirichlet simulation.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import ceil, factorial, floor


HALF, QUARTER, BASE = Q(1, 2), Q(1, 4), Q(5, 6)
N, M, W = 11, 129, 128
P = Q(M, 2)
K = 1024*N*M*M*W
DELTA_T = Q(1, K)
L = 128*K*K
NAMES = ("0", "a+", "b+", "X", "a-", "b-", "c+", "d+", "Y", "c-", "d-", "Z", "O")
X, Y, Z, O = (NAMES.index(s) for s in ("X", "Y", "Z", "O"))
PROBES = (X, Y, Z)
ROWS = tuple(product((0, 1), repeat=4))


def require(test, detail):
    if not test:
        raise ArithmeticError(detail)


@dataclass(frozen=True)
class Geometry:
    centers: tuple
    radii: tuple


def times(bits):
    a, b, c, d = bits
    return (0, 1+a, 3+b, 5, 8-a, 10-b, 11+c, 13+d, 15, 18-c, 20-d, W)


def design():
    """One common threshold table; no access to a particular input."""
    w = times((0, 0, 0, 0))
    nominal = [None]+[-HALF if j in PROBES else -P for j in range(1, N+1)]
    return {i: sum(nominal[j]*(w[i]-w[j]) for j in range(1, i))
            + (64 if i == Z else 3*P/2) for i in PROBES}


def board(bits, thresholds):
    w = times(bits)
    center = ((HALF, 1),)
    positions, depths = [()], [Q(1)]
    for i in range(1, N+1):
        t = BASE+DELTA_T*w[i]
        if i in thresholds:
            side, radius = -1, t+2*(QUARTER+DELTA_T*thresholds[i])
        else:
            side, radius = 1, BASE+1/(4*P)
        positions.append(center+((t, side),))
        depths.append(radius)
    positions.append(center)
    depths.append(BASE+1/(16*N*P))
    return Geometry(tuple(positions), tuple(depths))


def difference(a, b):
    terms = dict(a)
    for t, coefficient in b:
        terms[t] = terms.get(t, 0)-coefficient
    return sorted((t, sign) for t, sign in terms.items() if sign)


def hierarchy(g):
    """Recover the chain and the order of the anchor's signed log weights."""
    count = len(g.centers)
    anchor, end = 0, count-1
    require(count == N+2 == len(g.radii) and count % 2 == 1, "size or parity")
    mat = [[None]*count for _ in range(count)]
    for i in range(count):
        mat[i][i] = g.radii[i]
        for j in range(i):
            terms = difference(g.centers[i], g.centers[j])
            require(1 <= len(terms) <= 2 and all(abs(a) == 1 for _, a in terms),
                    "distance not a unit leading term plus at most one tail")
            if len(terms) == 2:
                require(terms[1][0]-terms[0][0] >= DELTA_T, "large distance correction")
            mat[i][j] = mat[j][i] = terms[0][0]

    offsets = {}
    for i in range(1, end):
        terms = difference(g.centers[i], g.centers[end])
        require(len(terms) == 1, "expected one signed offset")
        offsets[i] = terms[0][1]
    order = [anchor]+sorted(offsets, key=lambda i: mat[i][end])+[end]
    splits = [mat[i][end] for i in order[:-1]]
    require(all(mat[i][j] == splits[k] for k, i in enumerate(order[:-1])
                for j in order[k+1:]), "not a chain of pairwise depths")
    require(splits[0] == HALF and g.radii[anchor] == 2*splits[0] and
            max(g.radii) < 2, "anchor or radius bound")
    require(min(y-x for x, y in zip(splits, splits[1:])) >= DELTA_T and
            min(g.radii)-splits[-1] >= DELTA_T and
            2*splits[0]-splits[-1] >= DELTA_T, "separation or R/tau_last")
    return mat, order, splits, offsets


def analytic_constants():
    """Rational majorants for q and Delta, valid for every board row."""
    q = Q(factorial(12), (128*K)**12)
    delta = 10**4*K**3*L*q
    require(L*DELTA_T == 128*K and 100*delta < DELTA_T, "error hierarchy")
    # Every 2r_i < distance < d_last/4 annulus is complete. log 8 < 3.
    require(q < Q(".001") and 1-3*q > QUARTER and 3*q < QUARTER,
            "collars, disjoint disks, outer wall")
    require(128*K-3 > 64*K and L == 2*64*K*K, "period cap")
    mass, norm = (N+2)*K, 27*K*L
    require(2*mass*L+L*QUARTER < norm, "zero-period remainder")
    # At nonanchor centers the model oscillation and the tree log error
    # each cost <= 2 mass q. At the anchor and wall use <= 4 mass R.
    require(1/(1-2*q) < 2 and 2/(1-2*q) < 4, "log variations")
    # |e_i| <= 16 A |z_i| + 32 A sum r_j / |z_i-z_j|.
    # At the anchor the first term vanishes and ratios gain tau_last.
    regular = (2*16+2*32*(N+1))*norm*q
    anchor = 2*32*(N+1)*norm*q
    require(regular+2*mass*q < delta and anchor < delta and 4*mass*q < delta,
            "Delta and Delta*tau_last")
    # |log(1 +/- t)| in [t/2, 2t]; all later offsets <= q times this one.
    require(1/(1+q) > HALF and 1/(1-q) < 2, "anchor logarithms")
    require(HALF-4*(N-1)*K*q > Q(1, 3) > 3*delta, "strict signed priority")
    require(6*mass*q < L*DELTA_T, "room for model oscillation, log error and gain")
    return q, delta


def half_grid(lo, hi):
    return ceil(lo-HALF)+HALF, floor(hi-HALF)+HALF


def matvec(matrix, p):
    return tuple(sum(x*y for x, y in zip(row, p)) for row in matrix)


@dataclass(frozen=True)
class Result:
    periods: tuple
    values: tuple
    gates: tuple
    keep: Q
    exclude: Q


def solve(g, q, delta):
    """Infer integer gates using distances, radii, and budget constraints."""
    matrix, order, splits, side = hierarchy(g)
    width = HALF+2*delta/L
    count, end = len(order), order[-1]
    # Orient only the anchor. Enumerate every admissible total and
    # negative anchor period from the two corresponding edge lengths.
    t = splits[0]
    s0, s1 = half_grid(-width/t, width/t)
    a0, a1 = half_grid(-width/(g.radii[0]-t), 0)
    viable = []
    for ds, da in product(range(int(s1-s0)+1), range(int(a1-a0)+1)):
        total, anchor = s0+ds, a0+da
        joint = total*t
        leaf = joint+(g.radii[0]-t)*anchor
        second = joint+(splits[1]-t)*(total-anchor)
        seen = [Q(0), joint, leaf, second]
        if max(seen)-min(seen) <= width:
            viable.append((total, anchor, seen))
    require(len(viable) == 1, "orientation did not resolve total")
    total, anchor, seen = viable[0]
    require(total == anchor and seen[2] == -HALF, "cluster conservation")

    p = [None]*count
    path = [None]*count
    p[0], path[0] = anchor, seen[2]
    pending, node = total-anchor, seen[-1]
    gates = []
    for k, i in enumerate(order[1:-1], 1):
        if k > 1:
            node += (splits[k]-splits[k-1])*pending
            seen.append(node)
        slope = g.radii[i]-splits[k]
        require(slope > 0 and max(seen)-min(seen) <= width, "invalid prefix")
        # Relax all later leaves to a sum of bounded currents.
        remaining = (count-1-k)*K
        lo = max(-K, pending-remaining, (max(seen)-width-node)/slope)
        hi = min(K, pending+remaining, (min(seen)+width-node)/slope)
        first, last = half_grid(lo, hi)
        require(first-1 < lo <= first <= last <= hi < last+1,
                ("no admissible half-grid projection", i))
        # The sign of the offset alone decides which endpoint is preferred.
        p[i] = first if side[i] > 0 else last
        gates.append((i, first, last, p[i]))
        path[i] = node+slope*p[i]
        seen.append(path[i])
        pending -= p[i]
    p[end] = pending
    path[end] = node+(g.radii[end]-splits[-1])*pending
    require(max(map(abs, p)) <= K and sum(p) == total and
            all((v-HALF).denominator == 1 for v in p), "terminal current")
    values = matvec(matrix, p)
    require(values == tuple(path), "path integrals vs distance matrix")

    # Check feasibility and the forbidden neighbor of every signed gate.
    keep = min(min(-x, HALF+x) for x in values[1:])
    rejected = []
    for k, i in enumerate(order[1:-1], 1):
        step = side[i]
        alt = list(p)
        alt[i] -= step
        alt[end] += step
        other = matvec(matrix, alt)
        require(all(other[j] == values[j] for j in order[:k]), "backward influence")
        rejected.append(-HALF-other[i] if step > 0 else other[i])
    require(min(keep, min(rejected)) > DELTA_T, "physical leaf headroom")
    # The first term beats the entire tail even if some probes contribute
    # with the wrong sign. This puts the constructed vector below budget.
    i = order[1]
    require(-p[i]*side[i] > 0 and
            abs(p[i])/2-2*(N-1)*K*q > 2*delta, "positive model gain")
    return Result(tuple(p), values, tuple(gates), keep, min(rejected))


def check_logic(g, result, bits, thresholds):
    """Independent audit of thresholds, then (only now) check the truth table."""
    p = result.periods
    w = [None]
    for i in range(1, N+1):
        t, = difference(g.centers[i], g.centers[O])
        w.append((t[0]-BASE)/DELTA_T)
    labels = tuple(int(x+HALF) for x in p)
    probe = set()
    gaps = []
    for i in range(1, N+1):
        s = sum(p[j]*(w[i]-w[j]) for j in range(1, i))
        node = -QUARTER-DELTA_T*s
        t = BASE+DELTA_T*w[i]
        require(result.values[i] == node+(g.radii[i]-t)*p[i], "moment formula")
        if i not in thresholds:
            require(p[i] == -P, "pulse period")
            continue
        probe.add(i)
        threshold = ((g.radii[i]-t)/2-QUARTER)/DELTA_T
        require(threshold == thresholds[i], "threshold not encoded by fixed radius")
        gap = s-threshold
        require(gap != 0 and labels[i] == int(gap > 0), "threshold vs actual gate")
        gaps.append(gap)
    require(probe == set(PROBES), "probe locations")

    a, b, c, d = bits
    x, y, z = (labels[i] for i in PROBES)
    require(gaps[0] == P*(a+b-3*HALF), "first threshold signal")
    require(gaps[1] == P*(c+d-3*HALF)+10*x, "second threshold signal")
    # In particular this check uses only measured upstream integers.
    require(gaps[2] == 123*x+113*y-64, "balanced pulses did not cancel at Z")
    require((x, y, z) == (a*b, c*d, int(bool(a*b or c*d))), "Boolean output")
    require(labels[0] == 0 and labels[O] == 518-x-y-z, "terminal readout")
    return labels, tuple(gaps)


def fixed_parts(boards):
    reference = boards[ROWS[0]]
    for bits, g in boards.items():
        require(g.radii == reference.radii and
                all(g.centers[i] == reference.centers[i] for i in (0, X, Y, Z, O)),
                "changing radii or fixed center")
        for j, pair in enumerate(((1, 4), (2, 5), (6, 9), (7, 10))):
            flipped = list(bits)
            flipped[j] = 1-flipped[j]
            other = boards[tuple(flipped)]
            changed = tuple(i for i in range(N+2) if g.centers[i] != other.centers[i])
            require(changed == pair, "input moved another channel")
            require(sum(g.centers[i][-1][0] for i in pair) ==
                    sum(other.centers[i][-1][0] for i in pair), "unbalanced shift")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("inputs", nargs="*", type=int, metavar="bit",
                        help="optional a b c d to display the full gate sequence")
    args = parser.parse_args()
    if args.inputs and tuple(args.inputs) not in ROWS:
        parser.error("give either no arguments or four bits a b c d")
    example = tuple(args.inputs) if args.inputs else (1, 1, 0, 1)
    q, delta = analytic_constants()
    thresholds = design()
    boards = {bits: board(bits, thresholds) for bits in ROWS}
    fixed_parts(boards)
    print(f"N={N}, K={K}, L={L}, delta=1/K")
    print("T_X, T_Y, T_Z:", tuple(str(thresholds[i]) for i in PROBES))
    print("a b c d | X Y Z | S_X-T_X  S_Y-T_Y  S_Z-T_Z | O")
    rows = {}
    for bits, g in boards.items():
        result = solve(g, q, delta)
        labels, gaps = check_logic(g, result, bits, thresholds)
        rows[bits] = result, labels, gaps
        print(*bits, "|", *(labels[i] for i in PROBES), "|",
              *(str(x).rjust(8) for x in gaps), "|", labels[O])

    keep = min(r.keep for r, _, _ in rows.values())/DELTA_T
    exclude = min(r.exclude for r, _, _ in rows.values())/DELTA_T
    signals = tuple(min(abs(gap[i]) for _, _, gap in rows.values()) for i in range(3))
    require(keep == Q(129, 4) and exclude == Q(89, 4) and
            signals == (Q(129, 4), Q(89, 4), Q(49)), "global margin regression")
    print("Minimum accepted leaf margin / delta:", keep)
    print("Minimum rejected neighbor excess / delta:", exclude)
    print("Minimum absolute threshold gaps:", tuple(map(str, signals)))
    print("Example:", example)
    result, labels, _ = rows[example]
    for i, low, high, picked in result.gates:
        print(f"  {NAMES[i]}: p in [{low}, {high}], step 1 -> {picked}")
    print("Order:", NAMES)
    print("Optimal windings:", labels, "or", tuple(1-a for a in labels))
    print("PASS: all 16 rows, fixed probes and radii, independent balanced inputs,")
    print("      signed geometric gates, margins and exact upstream-only Z signal.")
    print("Conditional on the analytic comparison estimates; not a PDE simulation.")


if __name__ == "__main__":
    main()
