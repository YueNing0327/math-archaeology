"""Exact compiler and finite checks for the threshold rule in cascade.md.

Python 3.11+, standard library only:
  python -B verify_depth.py             # centered boards and legacy comparisons
  python -B verify_depth.py --compare-all   # both geometries, all rows
  python -B verify_depth.py --legacy 3 1 2 3  # original fan-out
  python -B verify_depth.py 9 3 5       # m*n
  python -B verify_depth.py 3 1 2 3     # (m+n)*k

A Layer specifies a finite local alphabet and f(previous_state, symbol).
Only the first argument must be nondecreasing. compile_board builds a fixed
geometry template from these local tables, not a joint table of answers.
Each setting is solved by one linear scan over actual geometric data.
The separate audit is also linear in the number of leaves. The analytic
threshold lemma, not a floating-point PDE calculation, supplies optimality.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from typing import Callable


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


@dataclass(frozen=True)
class Layer:
    limit: int
    alphabet: tuple
    transition: Callable[[int, int], int]


@dataclass(frozen=True)
class Block:
    # Lead and trail are the two undisplaced pulse times. A probe is
    # (time, side of R, 2*K*(radius_depth - 5/6)).
    lead: int
    trail: int
    shifts: dict
    probes: tuple


@dataclass(frozen=True)
class Stage:
    spec: Layer
    start: int
    copies: int
    blocks: tuple


@dataclass(frozen=True)
class Board:
    stages: tuple
    N: int
    M: int
    W: int
    K: int
    padded: bool
    centered: bool

    @property
    def probe_count(self):
        return sum(stage.spec.limit*stage.copies for stage in self.stages)


def cutoffs(layer, prev_limit):
    """For each local symbol invert the monotone column, including empty tails."""
    result = {}
    for x in layer.alphabet:
        values = tuple(layer.transition(j, x) for j in range(prev_limit+1))
        require(all(isinstance(y, int) and 0 <= y <= layer.limit for y in values),
                "transition outside the state alphabet")
        require(all(a <= b for a, b in zip(values, values[1:])),
                "transition decreases in its previous state")
        j = 0
        cuts = []
        for i in range(1, layer.limit+1):
            while j <= prev_limit and values[j] < i:
                j += 1
            cuts.append(j)
        result[x] = tuple(cuts)
    return result


def compile_board(layers, *, centered=True):
    """Precompute all fixed radii and probe positions, and local pulse tables."""
    layers = tuple(layers)
    require(layers, "need at least one layer")
    counts = []
    past = 0
    for r, layer in enumerate(layers):
        require(isinstance(layer.limit, int) and layer.limit > 0 and
                layer.alphabet and len(set(layer.alphabet)) == len(layer.alphabet),
                "invalid state bound or input alphabet")
        copies = 1 if r in (0, len(layers)-1) else (1+past)*(1 if centered else 16)
        counts.append(copies)
        past += layer.limit*copies
    raw = sum(layer.limit*(copies+2) for layer, copies in zip(layers, counts))
    padded = (raw % 2 == 0)
    N = raw+int(padded)
    M = 4096*(N+1)**3+1
    ratio = 256*(N+1)
    W = 2*M*ratio**(len(layers)-1)
    K = 1024*N*M*M*W
    require(N % 2 == M % 2 == 1 and M >= 4*N+1 and K >= 1024, "board bounds")
    # In units of 2K all radii (depths above 5/6) clear the final tick.
    # Anchor has depth 1, end has depth 5/6+1/(16NP), P=M/2.
    require(K > 150*W and K >= 6*(W+1) and K % (4*N*M) == 0 and
            K//(4*N*M) >= 2*(W+1) and K//M >= 2*(W+1), "radii clearance")
    require(ratio*(8*N*N+N) < M, "room for all blocks in a layer")

    stages = []
    start, prev_limit, prev_copies = M, 0, 1
    # Baseline prefix with all shifts zero, pulses 2p=-M, probes 2p=-1.
    mass = moment = 0
    older = 0
    for layer, copies in zip(layers, counts):
        if centered:
            # The older layers contribute h in [0,A]. Subtract A/2
            # in signal units. C=A+1 guarantees a half-unit margin
            # before the time offsets, whose total is <= N/B.
            require(prev_copies == older+1 and 128*N < ratio//2,
                    "centered fan-out or timing budget")
        else:
            # Original 16-fold fan-out: 2N/B + A*(1+1/B) < C/16.
            require(16*(2*N+older*(ratio//2+1)) < prev_copies*(ratio//2),
                    "legacy residue envelope")
        table = cutoffs(layer, prev_limit)
        unit = 2*(start//M)*prev_copies
        bound = unit*(prev_limit+1)
        bias = start*prev_copies*(2*prev_limit+1)
        if centered:
            bias += start*older  # twice the threshold shift W_r*A/2
        blocks = []
        base = start
        for i in range(layer.limit):
            shifts = {x: bound-unit*column[i] for x, column in table.items()}
            require(all(0 <= s <= bound for s in shifts.values()), "pulse range")
            mass -= M
            moment -= M*base
            probes = []
            for tick in range(base+bound+1, base+bound+copies+1):
                twice_t = mass*tick-moment+bias
                require(-2*N*M*W <= 2*twice_t <= -1, "threshold bounds")
                radius = 2*tick+K+2*twice_t
                require(2*(W+1) <= radius < 2*K and
                        100*(radius-2*tick) > 98*K, "fixed probe clearance")
                probes.append((tick, -1, radius))
                mass -= 1
                moment -= tick
            trail = base+2*bound+copies+1
            mass -= M
            moment -= M*trail
            blocks.append(Block(base, trail, shifts, tuple(probes)))
            base = trail+1
        require((base-start)*ratio < start, "overlapping layer scales")
        stages.append(Stage(layer, start, copies, tuple(blocks)))
        older += prev_limit*prev_copies
        prev_limit, prev_copies = layer.limit, copies
        start *= ratio
    return Board(tuple(stages), N, M, W, K, padded, centered)


def layout(board, inputs):
    """Each symbol changes only that layer's paired pulse offsets."""
    require(len(inputs) == len(board.stages), "one symbol per layer")
    radius = board.K//board.M
    for stage, x in zip(board.stages, inputs):
        require(x in stage.spec.alphabet, "symbol outside local alphabet")
        for block in stage.blocks:
            shift = block.shifts[x]
            yield (block.lead+shift, 1, radius)
            yield from block.probes
            yield (block.trail-shift, 1, radius)
    if board.padded:
        yield (board.W, 1, radius)


def scan(holes, N, M, W, K):
    """Read periods from geometry alone. All arithmetic is integral.

    Track twice S, twice T, and 4K times each normalized leaf potential.
    The analytic exclusion slack delta/4 becomes the integer 1.
    """
    mass = moment = last = 0
    result = []
    for tick, side, radius in holes:
        require(last < tick <= W and (last or side == 1), "order or first pulse")
        last = tick
        s = mass*tick-moment
        require(-N*M*W <= s <= 0, "prefix signal out of range")
        branch = radius-2*tick
        require(branch > 0 and radius >= 2*(W+1), "isolation")
        if side == 1:
            require(radius == K//M, "pulse radius")
            p, gap = -M, None
        else:
            require(side == -1 and (branch-K) % 2 == 0, "probe encoding")
            threshold = (branch-K)//2
            require(-2*N*M*W <= 2*threshold <= -1, "unusable threshold")
            gap = s-threshold
            require(2*abs(gap) >= 1, "threshold margin below 1/4")
            p = 1 if gap > 0 else -1
        potential = -K-2*s+p*branch
        other = potential-2*side*branch
        require(-2*K+1 <= potential <= -1, "chosen period outside headroom")
        require((other <= -2*K-1 if side == 1 else other >= 1),
                "preferred neighboring period not excluded")
        mass += p
        moment += p*tick
        result.append((tick, p, gap))
    require(len(result) == N and (-mass) % 2 == 1 and 0 < -mass <= N*M,
            "terminal half-period")
    terminal = -K+2*moment-mass*(K//(4*N*M))
    require(-2*K+1 <= terminal <= -1, "terminal headroom")
    return result


def audit(board, inputs):
    """Audit the measured pulse cancellation and decode all thermometer words."""
    measured = scan(layout(board, inputs), board.N, board.M, board.W, board.K)
    index = active = active_moment = shifted = 0
    older = 0
    prior, prev_limit, prev_copies = 0, 0, 1
    states = []
    min_gap = min_ratio = None
    max_residue = Fraction(0)
    for stage, x in zip(board.stages, inputs):
        scale = stage.start*prev_copies
        unit = 2*(stage.start//board.M)*prev_copies
        bias = scale*(2*prev_limit+1)
        # Reconstruct h from actual probe bits at the start of this layer.
        old_active = active-prior*prev_copies
        require(0 <= old_active <= older, "earlier probe count")
        if board.centered:
            bias += stage.start*older
        state = 0
        smallest = largest = None
        for i, block in enumerate(stage.blocks, 1):
            lead, p, gap = measured[index]
            index += 1
            require(p == -board.M and gap is None and shifted == 0, "leading pulse")
            shift = lead-block.lead
            shifted += shift
            require(shift % unit == 0, "nonintegral cutoff")
            cutoff = prev_limit+1-shift//unit
            require(0 <= cutoff <= prev_limit+1, "cutoff outside column")
            ideal = scale*(2*(prior-cutoff)+1)
            if board.centered:
                ideal += stage.start*(2*old_active-older)
                require(abs(ideal) >= stage.start, "centered ideal margin")
            bit = None
            for fixed in block.probes:
                w, p, gap = measured[index]
                index += 1
                require(w == fixed[0] and gap is not None, "probe moved")
                # Reconstruct the entire gap using only the uncancelled
                # current pulse and the already measured nonzero probes.
                recovered = board.M*shifted+2*(active*w-active_moment)-bias
                require(gap == recovered, "earlier pulse leaked through")
                residue = abs(gap-ideal)
                if board.centered:
                    B = 128*(board.N+1)
                    require(B*residue <= 2*board.N*stage.start and
                            64*abs(gap) > 63*stage.start, "centered margin")
                else:
                    require(8*residue < scale and 8*abs(gap) > 7*scale,
                            "legacy margin")
                count = (p+1)//2
                require(count == int(prior >= cutoff) and bit in (None, count),
                        "threshold comparison or inconsistent copies")
                bit = count
                active += count
                active_moment += count*w
                if smallest is None or abs(gap) < smallest:
                    smallest = abs(gap)
                if largest is None or residue > largest:
                    largest = residue
            require(not bit or state == i-1, "non-prefix state bits")
            state += bit
            tail, p, gap = measured[index]
            index += 1
            shifted += tail-block.trail
            require(p == -board.M and gap is None and shifted == 0,
                    "pulse pair did not cancel exactly")
        # Compare only after the whole layer has been decoded.
        require(state == stage.spec.transition(prior, x), "transition mismatch")
        states.append(state)
        older += prev_limit*prev_copies
        prior, prev_limit, prev_copies = state, stage.spec.limit, stage.copies
        denominator = 2*(stage.start if board.centered else scale)
        ratio = Fraction(smallest, denominator)
        min_ratio = ratio if min_ratio is None else min(min_ratio, ratio)
        min_gap = smallest if min_gap is None else min(min_gap, smallest)
        max_residue = max(max_residue, Fraction(largest, denominator))
    if board.padded:
        require(measured[index] == (board.W, -board.M, None), "parity pulse")
        index += 1
    require(index == board.N, "unconsumed leaves")
    return tuple(states), Fraction(min_gap, 2), min_ratio, max_residue


def arithmetic(D, add_first=False):
    symbols = tuple(range(D+1))
    first = Layer(D, symbols, lambda s, m: m)
    if add_first:
        return (first, Layer(2*D, symbols, lambda s, n: s+n),
                Layer(2*D*D, symbols, lambda s, k: s*k))
    return first, Layer(D*D, symbols, lambda s, n: s*n)


def chain(depth):
    layers = [Layer(1, (0, 1), lambda s, x: x)]
    for r in range(2, depth+1):
        layers.append(Layer(1, (0, 1), (lambda s, x: s & x) if r % 2 == 0
                            else (lambda s, x: s | x)))
    return layers


def outward(value, upper):
    """Small directed decimal for reporting only; decisions use exact ratios."""
    scale = 10**8
    scaled = value*scale
    ticks = -((-scaled)//1) if upper else scaled//1
    whole, frac = divmod(ticks, scale)
    return f"{whole}.{frac:08d}"


def run(name, layers, selected=None, *, legacy=False, compare_all=False):
    board = compile_board(layers, centered=not legacy)
    other = compile_board(layers, centered=legacy)
    original, compact = (board, other) if legacy else (other, board)
    if len(layers) == 6 and all(layer.limit == 1 for layer in layers):
        require((original.probe_count, compact.probe_count, compact.N+2)
                == (167042, 32, 47), "six-stage size regression")
    rows = product(*(layer.alphabet for layer in layers)) if selected is None else [selected]
    # By default compare every row on the small boards. For the large
    # legacy board compare both extreme rows and two alternating patterns;
    # the centered six-stage board still runs all 64 settings.
    samples = {tuple(layer.alphabet[ends[i % 2]] for i, layer in enumerate(layers))
               for ends in product((0, -1), repeat=2)}
    count = compared = 0
    minimum = ratio = None
    residue = Fraction(0)
    for row in rows:
        states, gap, rel, err = audit(board, row)
        if selected is not None or compare_all or other.N <= 10000 or row in samples:
            require(audit(other, row)[0] == states, ("stage mismatch", row))
            compared += 1
        minimum = gap if minimum is None else min(minimum, gap)
        ratio = rel if ratio is None else min(ratio, rel)
        residue = max(residue, err)
        count += 1
    copies = tuple(stage.copies for stage in board.stages)
    print(f"PASS {name}: {count} settings, N={board.N}, copies={copies}, "
          f"parity pulse={board.padded}")
    print(f"  probes legacy -> centered: {original.probe_count} -> {compact.probe_count}; "
          f"centered holes = {compact.N+2}; both versions agree on {compared} tested rows")
    print(f"  min |S-T| = {minimum}, min relative margin >= {outward(ratio, False)}, "
          f"max relative residue <= {outward(residue, True)}")
    if selected is not None:
        print("  inputs:", selected, "states:", states, "output:", states[-1])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--legacy", action="store_true",
                        help="use original fan-out for the main run")
    parser.add_argument("--compare-all", action="store_true",
                        help="also compare all 64 rows of the large legacy board")
    parser.add_argument("case", type=int, nargs="*", metavar="integer",
                        help="optional D m n for m*n, or D m n k for (m+n)*k")
    args = parser.parse_args()
    options = dict(legacy=args.legacy, compare_all=args.compare_all)
    print("Legacy: relative to W_r*C_prev." if args.legacy else
          "Centered: relative to W_r.")
    if args.case:
        D, *values = args.case
        if D < 1 or len(values) not in (2, 3) or not all(0 <= v <= D for v in values):
            parser.error("give D m n [k], with D>=1 and every input in 0..D")
        extra = len(values) == 3
        run("(m+n)*k" if extra else "m*n", arithmetic(D, extra), tuple(values), **options)
    else:
        # A current symbol need not enter monotonically.
        run("not x", [Layer(1, (0, 1), lambda s, x: 1-x)], **options)
        run("m*n D=9", arithmetic(9), **options)
        run("(m+n)*k D=3", arithmetic(3, True), **options)
        for depth in (4, 5, 6):
            run(f"AND/OR depth={depth}", chain(depth), **options)
    print("Geometry and signed-period checks assume the analytic threshold lemma in cascade.md.")


if __name__ == "__main__":
    main()
