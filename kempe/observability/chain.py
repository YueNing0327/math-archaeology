"""Exact path design with r freely chosen linear constraints. Python 3.11+.

    python -B kempe/observability/chain.py
    python -B kempe/observability/chain.py 5 1 --masses 1 2 3 1 2 --lengths 1/2 3/2 10 2
    python -B kempe/observability/chain.py --check

Station numbers, cut positions and inclusive block endpoints are 1-based.
Weights[j-1] pays for (x[j+1]-x[j])/length[j] in that numbering. The
station norm squared is sum(mu[i]*x[i]**2), not divided by total mass.
Known information: total weighted sum plus each of the first r block sums.
See chain.md for the global bound with arbitrary freely chosen constraints.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import accumulate, combinations
from math import lcm


@dataclass(frozen=True)
class ChainDesign:
    masses: tuple[Fraction, ...]
    lengths: tuple[Fraction, ...]
    cuts: tuple[int, ...]               # cut j: station j | station j+1
    centers: tuple[Fraction, ...]       # cumulative coordinate, station 1 at 0
    cost: Fraction                      # C
    weights: tuple[Fraction, ...]       # includes zero-budget edges
    ramp: tuple[Fraction, ...]          # divide by sqrt(C) for a unit witness

    @property
    def blocks(self):
        ends = (0, *self.cuts, len(self.masses))
        return tuple((start + 1, end) for start, end in zip(ends, ends[1:]))

    @property
    def gamma2(self):
        return 1 / self.cost


def _positive(values, size, name):
    if values is None:
        return (Fraction(1),) * size
    items = tuple(Fraction(str(v)) if isinstance(v, float) else Fraction(v)
                  for v in values)
    if len(items) != size or any(v <= 0 for v in items):
        raise ValueError(f"{name}: expected {size} positive values")
    return items


def _integers(values):
    scale = lcm(*(v.denominator for v in values))
    return [v.numerator * (scale // v.denominator) for v in values], scale


def _partition(masses, lengths, b):
    """Prefix moments + exact DP. O(b n^2) arithmetic, O(b n) storage."""
    n = len(masses)
    mass, mass_scale = _integers(masses)
    steps, length_scale = _integers(lengths)
    coords = list(accumulate(steps, initial=0))
    zeroth, first, second = [0], [0], [0]
    for m, s in zip(mass, coords):
        zeroth.append(zeroth[-1] + m)
        first.append(first[-1] + m * s)
        second.append(second[-1] + m * s * s)

    def cost(start, end):
        # Half-open 0-based interval. Postpone the common scale to the end.
        total = zeroth[end] - zeroth[start]
        moment = first[end] - first[start]
        square = second[end] - second[start]
        return Fraction(total * square - moment * moment, total)

    # Only retain endpoints leaving at least one station per future block.
    # Ties: latest split; in unit chains the longer blocks then come first.
    previous = {0: Fraction(0)}
    parent = []
    for count in range(1, b + 1):
        current, splits = {}, {}
        ends = (n,) if count == b else range(count, n - b + count + 1)
        for end in ends:
            best, split = None, None
            for start, prefix in previous.items():
                if start >= end:
                    break  # previous was filled in strictly increasing order
                trial = prefix + cost(start, end)
                if best is None or trial <= best:
                    best, split = trial, start
            current[end], splits[end] = best, split
        parent.append(splits)
        previous = current
    end = n
    cuts = []
    for splits in reversed(parent[1:]):
        end = splits[end]
        cuts.append(end)
    return tuple(reversed(cuts)), previous[n] / (mass_scale * length_scale**2)


def design(n=12, r=2, *, masses=None, lengths=None):
    """Return a ChainDesign. Omitted masses and lengths are all one.

    Supply n positive masses and n-1 positive lengths (ints, Fractions,
    decimal/fraction strings; floats use their displayed decimal spelling).
    The r extra weighted sums use result.blocks[:-1]. Input constraints must
    be designable: this does not solve a problem with fixed prior vectors.
    """
    if type(n) is not int or type(r) is not int or n < 2 or not 0 <= r <= n - 2:
        raise ValueError("Need integer n >= 2 and 0 <= r <= n-2")
    masses = _positive(masses, n, "masses")
    lengths = _positive(lengths, n - 1, "lengths")
    cuts, cost = _partition(masses, lengths, r + 1)
    coords = tuple(accumulate(lengths, initial=Fraction(0)))
    centers = []
    weights = [Fraction(0)] * (n - 1)
    ramp = [Fraction(0)] * n
    start = 0
    for end in (*cuts, n):
        center = (sum(masses[i] * coords[i] for i in range(start, end))
                  / sum(masses[start:end]))
        centers.append(center)
        tail = Fraction(0)
        for i in range(end - 1, start - 1, -1):
            ramp[i] = coords[i] - center
            tail += masses[i] * ramp[i]
            if i > start:
                weights[i - 1] = lengths[i - 1] * tail / cost
        start = end
    return ChainDesign(masses, lengths, cuts, tuple(centers), cost,
                       tuple(weights), tuple(ramp))


def _require(condition, message):
    if not condition:
        raise AssertionError(message)


def verify(plan):
    """Check this design's achieved response by an exact PSD certificate.

    For one block with weighted mean zero and edge gradients g, the norm
    squared is g^T K g by the pairwise variance identity. K[j,k] equals
    length[j]*length[k] times the masses strictly outside the two edges
    (left through j, right after k, for j<=k), divided by the block mass.
    The verified identity C*w = K*1 gives

       C*sum(w[j]*g[j]^2) - g^T K g
         = sum_{j<k} K[j,k]*(g[j]-g[k])^2 >= 0.

    The ramp attains equality. This checks attainment, not the general
    theorem that rules out doing better by choosing different priors.
    """
    mu, lengths, w = plan.masses, plan.lengths, plan.weights
    n = len(mu)
    _require(n >= 2 and len(lengths) == len(w) == n - 1, "bad dimensions")
    _require(min(mu) > 0 and min(lengths) > 0 and plan.cost > 0, "bad scale")
    _require(len(plan.ramp) == n and len(plan.centers) == len(plan.blocks),
             "bad witness dimensions")
    _require(sum(w) == 1 and min(w) >= 0, "bad budget")
    _require(tuple(j for j, v in enumerate(w, 1) if not v) == plan.cuts,
             "zero-weight edges do not agree with cuts")
    coords = list(accumulate(lengths, initial=Fraction(0)))
    for (lo, end), center in zip(plan.blocks, plan.centers):
        start = lo - 1
        left = list(accumulate(mu[start:end]))
        total = left[-1]
        _require(sum(mu[i] * plan.ramp[i] for i in range(start, end)) == 0,
                 "a block sum is nonzero")
        _require(all(plan.ramp[i] == coords[i] - center for i in range(start, end)),
                 "incorrect centered ramp")
        # Accumulate row sums from the upper triangle of K, not tail moments.
        rows = [Fraction(0)] * (end - start - 1)
        for j in range(len(rows)):
            for k in range(j, len(rows)):
                entry = (lengths[start+j] * lengths[start+k] * left[j]
                         * (total - left[k]) / total)
                _require(entry > 0, "negative or zero variance kernel entry")
                rows[j] += entry
                if j != k:
                    rows[k] += entry
        _require(all(v == plan.cost * w[start+j] for j, v in enumerate(rows)),
                 "failed PSD row certificate")
    norm2 = sum(m * z * z for m, z in zip(mu, plan.ramp))
    energy = sum(v * ((plan.ramp[j+1] - plan.ramp[j]) / lengths[j])**2
                 for j, v in enumerate(w))
    _require(norm2 == plan.cost and energy == 1, "ramp does not attain equality")
    return True


def _exhaustive(masses, lengths):
    """Independent reference: enumerate cuts, price blocks by pair distances."""
    n = len(masses)
    best, count = {}, 0
    for r in range(n - 1):
        for cuts in combinations(range(1, n), r):
            total = Fraction(0)
            lo = 0
            for hi in (*cuts, n):
                total += sum(masses[i] * masses[j] * sum(lengths[i:j])**2
                             for i, j in combinations(range(lo, hi), 2)) / sum(masses[lo:hi])
                lo = hi
            if r not in best or total < best[r]:
                best[r] = total
            count += 1
    return best, count


def check():
    """Run exact independent enumeration, PSD, scaling, and chain.html checks."""
    exhausted = solved = uniform = 0
    for n in range(2, 10):
        for seed in range(4):
            masses = tuple(Fraction(1 + seed * (i + 1) % 7, 1 + seed * i % 3)
                           for i in range(n))
            lengths = tuple(Fraction(1 + seed * (2*i + 3) % 11, 1 + seed * (i + 2) % 5)
                            for i in range(n - 1))
            expected, count = _exhaustive(masses, lengths)
            exhausted += count
            for r, cost in expected.items():
                plan = design(n, r, masses=masses, lengths=lengths)
                _require(plan.cost == cost and len(plan.cuts) == r,
                         f"exhaustive mismatch n={n}, r={r}, family={seed}")
                verify(plan)
                solved += 1

    # Independent balanced-block formulas and tie convention used by chain.html.
    for n in range(2, 21):
        for r in range(n - 1):
            short, extra = divmod(n, r + 1)
            sizes = [short + 1] * extra + [short] * (r + 1 - extra)
            cost12 = sum(size * (size**2 - 1) for size in sizes)
            expected = [Fraction(6*j*(size-j), cost12)
                        for size in sizes for j in range(1, size + 1)][:-1]
            plan = design(n, r)
            _require(plan.cuts == tuple(accumulate(sizes[:-1])), "uniform tie")
            _require(plan.gamma2 == Fraction(12, cost12), "uniform response")
            _require(plan.weights == tuple(expected), "uniform budget")
            verify(plan)
            uniform += 1

    mu, ell = (1, 2, 3, 1, 2), ("1/2", "3/2", 10, 2)
    example = design(5, 1, masses=mu, lengths=ell)
    verify(example)
    _require(example.cuts == (3,) and example.cost == 7, "nonuniform cost")
    _require(example.weights == (Fraction(1, 12), Fraction(15, 28), 0, Fraction(8, 21)),
             "nonuniform weights")
    scaled = design(5, 1, masses=[3*x for x in mu],
                    lengths=[Fraction(x)*Fraction(2, 5) for x in ell])
    verify(scaled)
    _require(scaled.cost == Fraction(12, 25)*example.cost
             and scaled.weights == example.weights, "scaling")
    print(f"PASS: {exhausted} partitions, {solved} DP optima; "
          f"{uniform} uniform formulas; nonuniform and rescaled examples.")
    print(f"Exact PSD and ramp checks: {solved + uniform + 2} designs.")


def main():
    parser = ArgumentParser(description="Optimal weighted chain; designable priors.")
    parser.add_argument("n", type=int, nargs="?", default=12, help="number of stations")
    parser.add_argument("r", type=int, nargs="?", default=2, help="number of additional priors")
    parser.add_argument("--masses", nargs="+", help="n positive rationals")
    parser.add_argument("--lengths", nargs="+", help="n-1 positive rationals")
    parser.add_argument("--check", action="store_true", help="run exact self-tests")
    args = parser.parse_args()
    if args.check:
        check()
        return
    try:
        plan = design(args.n, args.r, masses=args.masses, lengths=args.lengths)
    except (ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    verify(plan)
    print("Stations (1-based inclusive):", plan.blocks)
    print("Additional weighted sums on:", plan.blocks[:-1])
    print("Zero budget after stations:", plan.cuts)
    print("Block centers:", ", ".join(map(str, plan.centers)))
    print("Edge weights:", ", ".join(map(str, plan.weights)))
    print("C =", plan.cost, "  Gamma^2 =", plan.gamma2)
    with localcontext() as context:
        context.prec = 13
        gamma = (Decimal(plan.gamma2.numerator) / Decimal(plan.gamma2.denominator)).sqrt()
    print("Gamma ~", gamma)
    print("PASS: exact PSD and equality witness.")


if __name__ == "__main__":
    main()
