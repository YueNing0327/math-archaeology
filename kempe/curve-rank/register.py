"""Exact register examples. See register.md. Python 3.11+, no external packages.

python -B kempe/curve-rank/register.py
python -B kempe/curve-rank/register.py --left 6 --right 6 --steps 100 --factor 1000 --json

No roots of the large final polynomial are found numerically. Integer factors
and the base of the final substitution are kept separate, including in JSON.
"""
import argparse
from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction as Q
from itertools import combinations
import json

if __package__:
    from . import cluster
else:
    import cluster


@dataclass(frozen=True)
class Register:
    p: int
    q: int
    factor: int = 1

    def __post_init__(self):
        if not (self.p >= self.q >= 1 and self.factor >= 1):
            raise ValueError("Require left >= right >= 1, factor >= 1.")

    @property
    def d(self):
        return self.p + self.q + 3

    @property
    def steps(self):
        return 2*((1 << self.q)-1) + int(self.p > self.q)

    @property
    def pairs(self):
        B = (1 << self.p) + (1 << self.q)
        return [(1-(B << i), 1-((B-1) << i)) for i in range(self.p)] + [
            (1+(B << (self.p+j)), 1+(B << (self.p+j))+(1 << j))
            for j in range(self.q)]

    @property
    def scale(self):
        B = (1 << self.p) + (1 << self.q)
        R = (32*B) << (self.p+self.q)
        return (4*self.factor*self.steps, R, 11*self.d)

    def state(self, n):
        if not 0 <= n <= self.steps:
            raise ValueError("Station index outside the chain.")
        return ((n+1)//2, (1 << self.q)-1-n//2, 1-n%2)

    def selected(self, n):
        x, y, b = self.state(n)
        bits = x | (y << self.p)
        return [pair[(bits >> i) & 1] for i, pair in enumerate(self.pairs)], b

    def target(self):
        # The two monic quadratics, with the second multiplied by 4.
        roots = [1]+[r for pair in self.pairs for r in pair]
        return cluster.multiply([cluster.polynomial(roots), [2, -2, 1], [13, -12, 4]])

    def matrix(self, n):
        roots, b = self.selected(n)
        other = [1]+[sum(pair)-r for pair, r in zip(self.pairs, roots)]
        quadratics = ([2, -2, 1], [13, -12, 4])
        first = cluster.times(cluster.polynomial(other), quadratics[1-b])
        second = cluster.times(cluster.polynomial(roots), quadratics[b])+[0]
        assert first[-1] * second[-2] == 4
        # Twice the symmetric product representing 4g, i.e. 8 L.
        return [[a*y+b0*x for x, y in zip(first, second)]
                for a, b0 in zip(first, second)]


def root_sum(model, n):
    roots, b = model.selected(n)
    return sum(roots)+2+b


def check_layer(model):
    """Enumerate all rank-two partitions; do not assume a register structure."""
    m = model.d-1
    real = sorted([1]+[v for pair in model.pairs for v in pair])
    assert len(set(real)) == len(real) and 0 not in real
    allowed = {}
    total = 0
    level = root_sum(model, 0)
    for bits in range(4):
        extra = 2*(bits & 1)+3*(bits >> 1)
        for chosen in combinations(real, m-2*bits.bit_count()):
            total += 1
            if sum(chosen)+extra != level:
                continue
            colors = [int(x in chosen) for x in real]+[1]  # infinity
            labels = tuple(tuple(colors[i] != colors[(i+1) % len(colors)]
                                 for i in range(parity, len(colors), 2))
                           for parity in (0, 1))
            allowed[chosen, bits] = labels
    chain = []
    for n in range(model.steps+1):
        roots, b = model.selected(n)
        chain.append(allowed.pop((tuple(sorted(roots)), 1 << b)))
    assert not allowed
    for j, (u, v) in enumerate(chain):
        for i, (s, t) in enumerate(chain[:j]):
            assert ((s == u or t == v) == (j-i == 1))
    return total


def check_matrix(model, n, target):
    matrix = model.matrix(n)
    d = model.d
    assert cluster.read(sum(matrix, [])) == [2*a for a in target]+[0]
    assert matrix[d][d] == 0 and matrix[d][d-1] == 4
    assert matrix[d-1][d-1] == 2*target[2*d-2]+8*root_sum(model, n)
    return matrix


def check_edge(model, n):
    roots, b = model.selected(n)
    new, c = model.selected(n+1)
    assert b+c == 1 and root_sum(model, n) == root_sum(model, n+1)
    changes = [i for i, (x, y) in enumerate(zip(roots, new)) if x != y]
    assert changes and all((i < model.p) == (n % 2 == 0) for i in changes)
    # E' is affine. Check both ends using conjugate nodes a+i and a-i.
    for values, k in [(roots, b), (new, c)]:
        derivative = -sum((r-1)*(y-x) for r, x, y in zip(values, roots, new))
        derivative -= Q(k*(c-b), 2)
        assert derivative > Q(1, 2)


def check_reversal(model):
    """Check the actual integer coefficients after scaling and reversal."""
    multiplier, base, power = model.scale
    H = multiplier*base**power
    d = model.d
    final = [0]+[c*H**i for i, c in enumerate(model.target())][::-1]
    assert final[0] == 0 and final[-1] != 0
    for n in (0, model.steps//2, model.steps):
        raw = model.matrix(n)
        actual = [raw[d-i][d-j]*H**(2*d-i-j) for i in range(d+1) for j in range(d+1)]
        assert cluster.read(actual) == [2*c for c in final]


def check_interpolation(model, n, s):
    """Verify the square-root interpolation modulo each factor, without
    approximating roots or treating a complex square root as a real one.
    The square of the interpolant modulo Q_s is uniquely prescribed.
    """
    roots, b = model.selected(n)
    new, c = model.selected(n+1)
    nodes = [x+s*(y-x) for x, y in zip(roots, new)]
    center = 1+Q(1, 2)*(b+s*(c-b))
    factors = [[-x, 1] for x in nodes]+[[center**2+1, -2*center, 1]]
    modulus = cluster.multiply(factors)
    assert len(modulus) == model.d and modulus[-2] == -root_sum(model, n)
    assert all(abs(a-b0) >= 1 for a, b0 in combinations(nodes, 2))
    sign = 1 if n % 2 == 0 else -1
    signed = [Q(sign*c, 4) for c in model.target()]
    for x, y, r in zip(roots, new, nodes):
        value = cluster.at(signed, r)
        assert (value > 0 if x != y else value == 0)
    assert any(cluster.remainder(signed, factors[-1]))
    # CRT basis is orthogonal modulo Q_s; cross terms vanish upon squaring.
    basis = list(cluster.idempotents(factors))
    squared = [0]
    for i, e in enumerate(basis):
        for other in basis[:i]:
            assert not any(cluster.remainder(cluster.times(e, other), modulus))
        term = cluster.multiply([e, e, cluster.remainder(signed, factors[i])])
        squared = cluster.combine((1, squared), (1, term))
    assert not any(cluster.remainder(cluster.combine((1, signed), (-1, squared)), modulus))


def check_budgets(model):
    """Use the full register rectangle, including states off the cheap layer.

    Distances here are total variations of root sums, not Euclidean lengths.
    A step fixes one register, and may change the other and the carrier.
    """
    states = [(x, y, b) for x in range(1 << model.p)
              for y in range(1 << model.q) for b in (0, 1)]
    costs = {model.state(0): 0}
    count = 0
    for budget in range(1, model.steps+1):
        # Equal states are included as zero-cost waits.
        costs = {v: min((length+abs(sum(v)-sum(u))
                         for u, length in costs.items()
                         if v[0] == u[0] or v[1] == u[1]), default=10**9)
                 for v in states}
        if budget >= 2:
            for k in range(budget, model.steps+1):
                assert costs[model.state(k)] == 2*((k-budget+1)//2)
                count += 1
    return count


def verify():
    partitions = edges = samples = 0
    for p in range(1, 5):
        for q in range(1, p+1):
            model = Register(p, q)
            partitions += check_layer(model)
            if p <= 3:
                check_reversal(model)
            target = model.target()
            for n in range(model.steps+1):
                check_matrix(model, n, target)
                if n < model.steps:
                    check_edge(model, n)
                    edges += 1
                    if p <= 3:
                        for s in [Q(1, 3), Q(1, 2), Q(3, 4)]:
                            check_interpolation(model, n, s)
                            samples += 1
    checks = sum(check_budgets(Register(p, q))
                 for p in range(1, 5) for q in range(1, p+1))
    print(f"{checks} window budgets checked by root-sum dynamic programming.")
    print(f"{partitions} partitions: root-sum layers and both arc labels verified.")
    print(f"{edges} carries, {samples} exact interpolation checks; reversal passed.")
    model = Register(6, 6, 1000)
    target = model.target()
    for n in range(model.steps+1):
        check_matrix(model, n, target)
        if n < model.steps:
            check_edge(model, n)
    assert model.steps == 126 and model.state(100) == (50, 13, 1)
    print("Degree 30: all 127 stations passed, including 0 -> 100 and 0 -> 126.")


def exact_text(value):
    """Export decimal integer strings even beyond Python's int-to-str limit."""
    return str(Decimal(value))


def json_safe(value, *, coefficient=False):
    if isinstance(value, (tuple, list)):
        return [json_safe(x, coefficient=coefficient) for x in value]
    if isinstance(value, int) and (coefficient or abs(value) >= 2**53):
        return exact_text(value)
    return value


def example(model, steps):
    if not 2 <= steps <= model.steps:
        raise ValueError(f"Require 2 <= steps <= {model.steps}.")
    target = model.target()
    start = check_matrix(model, 0, target)
    end = check_matrix(model, steps, target)
    multiplier, base, power = map(exact_text, model.scale)
    return {
        "degree": 2*model.d, "chain_length": model.steps, "windows": steps,
        "start": model.state(0), "end": model.state(steps),
        "minimum_penalty_factor": model.factor,
        "H": f"{multiplier} * {base} ** {power}",
        "target_rule": "F(t) = sum(a[i]*H**i*t**(2*d-i))",
        "a": target,
        "matrix_rule": "For array W: matrix[d-i,d-j] = W[i][j]*H**(i+j)/2",
        "W_start": start, "W_end": end,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--left", type=int, default=6)
    parser.add_argument("--right", type=int, default=6)
    parser.add_argument("--steps", type=int, help="End station (default: last station)")
    parser.add_argument("--factor", type=int, default=1, help="J in register.md")
    parser.add_argument("--json", action="store_true", help="Emit exact scaled matrices and target")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Do not disable assertions.")
    try:
        model = Register(args.left, args.right, args.factor)
        data = example(model, model.steps if args.steps is None else args.steps)
    except ValueError as error:
        parser.error(str(error))
    if args.json:
        safe = {key: json_safe(value, coefficient=key in {"a", "W_start", "W_end"})
                for key, value in data.items()}
        print(json.dumps(safe, indent=2))
        return
    verify()
    print("Example (use --json for the exact coefficient arrays):")
    for field in ("degree", "chain_length", "windows", "start", "end", "minimum_penalty_factor", "H"):
        print(f"  {field}: {data[field]}")


if __name__ == "__main__":
    main()
