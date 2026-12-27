"""Standard library only. Finite algebra tests; not a proof over real exponents."""
from fractions import Fraction as Q
from itertools import permutations
from math import exp, log
from random import Random

rng = Random(842026)
all_indices = tuple(range(5))
inside = all_indices[:4]


def zeros():
    return [[Q(0) for j in all_indices] for i in all_indices]


def add_cycle(weights, order, mass):
    for i, j in zip(order, order[1:] + order[:1]):
        weights[i][j] += mass


def balanced(weights):
    return all(sum(row) == sum(col) for row, col in zip(weights, zip(*weights)))


def four_required(weights, k=4):
    def score(order):
        a, b, c, d = order
        return (weights[d][a] - weights[a][c] - weights[a][d]
                - weights[b][d] - sum(weights[k][j] for j in (b, c, d)))
    return max(Q(0), max(map(score, permutations(i for i in all_indices if i != k))))


def balanced_scalars(qstar):
    # Solve row-scaled balance directly, s[3] = 1, before applying capacities.
    system = [[((sum(qstar[i]) if i == j else -qstar[j][i])
                if j != 3 else qstar[j][i])
               for j in inside] for i in inside[:3]]
    for i in range(3):
        pivot = system[i][i]
        assert pivot > 0
        system[i] = [x / pivot for x in system[i]]
        for j in range(3):
            if j != i:
                system[j] = [x - system[j][i]*v for x, v in zip(system[j], system[i])]
    answer = [row[-1] for row in system] + [Q(1)]
    assert min(answer) > 0
    return answer


def peel(weights, qstar, lower, upper):
    ratios = balanced_scalars(qstar)
    lo = max(a / r for a, r in zip(lower, ratios))
    hi = min(a / r for a, r in zip(upper, ratios))
    removed = zeros()
    remaining = [list(row) for row in weights]
    for i in inside:
        s = hi * ratios[i]
        alpha = max(lower[i], s)
        assert 0 < s <= alpha <= upper[i] < 1
        if lo <= hi:
            assert alpha == s
        for j in inside:
            removed[i][j] = s*qstar[i][j]
            remaining[i][j] -= removed[i][j]
            angular = (alpha - s)*qstar[i][j]
            free = (1-alpha)*qstar[i][j] + (weights[i][j]-qstar[i][j])
            assert min(angular, free) >= 0
            assert remaining[i][j] == angular + free
    assert balanced(removed) and balanced(remaining)
    assert any(hi * ratios[i] == upper[i] for i in inside)
    u = four_required(remaining)
    for i in inside:
        assert u <= sum(remaining[i][j] for j in inside)
    return lo, hi, u


def symmetric_example():
    for eps in [Q(1, 10**12), Q(1, 101), Q(1, 14), Q(1, 13),
                Q(1, 10), Q(1, 5), Q(100)]:
        weights = zeros()
        for i, j in permutations(all_indices, 2):
            weights[i][j] = eps
        add_cycle(weights, inside, Q(1))
        assert balanced(weights)
        assert four_required(weights) == max(0, 1 - 5 * eps)
        assert all(four_required(weights, k) == 0 for k in inside)
        assert (four_required(weights) <= 8*eps) == (eps >= Q(1, 13))
        qstar = zeros()
        for i, j in permutations(inside, 2):
            qstar[i][j] = weights[i][j] * Q(9 + (j-i) % 4, 13)
        lo, hi, _ = peel(weights, qstar, [Q(1, 5)]*4, [Q(4, 5)]*4)
        assert lo < hi
    print("cyclic symmetric example: 7 exact base flows, all 5 face counts pass")


def synthetic_flows():
    complete = remaining_difficult = 0
    for trial in range(500):
        weights = zeros()
        for i, j in permutations(all_indices, 2):
            weights[i][j] = Q(1, 100)
        add_cycle(weights, inside, Q(rng.randint(2, 100)))
        for _ in range(rng.randrange(3, 12)):
            order = rng.sample(all_indices, rng.randint(2, 5))
            add_cycle(weights, order, Q(rng.randint(1, 39), 13))
        assert balanced(weights)
        qstar = zeros()
        lower, upper = [], []
        for i in inside:
            lower.append(Q(rng.randrange(80), 100))
            upper.append(Q(rng.randrange(80, 100), 100))
            for j in inside:
                qstar[i][j] = weights[i][j] * Q(rng.randrange(10, 100), 100)
        lo, hi, u = peel(weights, qstar, lower, upper)
        complete += lo <= hi
        remaining_difficult += u > 8*min(weights[i][4] for i in inside)
        # Different experiment: the sufficient small-ratio hypotheses of §5.
        ratio = max(weights[i][j] for i,j in permutations(all_indices, 2))
        ratio /= min(weights[i][j] for i,j in permutations(all_indices, 2))
        lower, upper = [], []
        for i in inside:
            tau = Q(rng.randrange(1, 101), 100)/ratio
            loss = Q(rng.randrange(1, 201), 100)*tau*weights[i][4]
            total = sum(weights[i][:4])
            loss = min(loss, total/2)
            for j in inside:
                qstar[i][j] = weights[i][j]*(1-loss/total)
            gstar = (total-loss)/tau
            g = gstar - 2*weights[i][4] - loss
            assert g > 0
            a = g/gstar
            upper.append(a)
            lower.append(a*Q(999, 1000))
            gap = total-a*(total-loss)
            assert gap == loss + (2*weights[i][4]+loss)*(total-loss)/gstar
            assert gap <= 6*tau*weights[i][4]
        _, _, u = peel(weights, qstar, lower, upper)
        assert u <= 6*min(weights[i][4] for i in inside)
    print("synthetic flow algebra:", trial+1, "interval intersections:", complete,
          "unrestricted residual U>8r:", remaining_difficult)
    print("strong-own algebra:", trial+1, "upper bounds U<=6r pass")


def endpoint_identity():
    # Exact algebra under the scalar hypotheses, including disjoint intervals.
    for trial in range(500):
        gstar = Q(rng.randint(2, 40))
        c = gstar + rng.randint(1, 10)
        rho = Q(rng.randint(1, 9), 10)
        g = gstar*(rho + (1-rho)*Q(rng.randrange(10), 10))
        qk = (gstar-g)*Q(rng.randint(1, 5), 10)
        d = gstar-g-2*qk
        lo = max(Q(0), (rho*c-g)/(c-gstar))
        hi = g/gstar
        assert lo <= rho <= hi < 1
        alpha = lo + (hi-lo)*Q(rng.randint(0, 10), 10)
        kappa = g-alpha*gstar
        assert max(Q(0), (rho-alpha)*c) <= kappa
        steps = rng.randint(1, 5)
        ends = sorted(Q(t, 100) for t in rng.sample(range(101), 2*steps))
        length = sum(b-a for a, b in zip(ends[::2], ends[1::2]))
        pos = [e for e in ends if e > 0]
        n = len(pos)
        assert sum(pos) >= length
        v1 = c+1
        sumv = sum(v1-(1-t)*c for t in pos)
        sumw = alpha*sumv + (1-alpha)*n*v1 - kappa*(n-sum(pos))
        lhs = sumw-g*length
        rhs = 2*qk*n + alpha*(sumv-gstar*length)+(1-alpha)*n*(v1-gstar)+d*n
        assert lhs-rhs == kappa*(sum(pos)-length) >= 0
    print("endpoint algebra:", trial+1, "exact identities pass")


def angular_checks():
    # Finite floating-point sanity checks; §3 gives analytic proofs.
    def phi(r):
        return r if r <= 4 else 4*(1+log(r/4))

    peak = 0.0
    for j in range(1, 20001):
        length = j/20000
        reduced = length*exp(-min(log(2), (1-length)/(6*length)))
        used = length*phi(2/reduced)
        peak = max(peak, used)
        assert used <= 12/5
    print("last edge: sampled max f*Phi(2/L) =", round(peak, 9))
    count = 0
    for p in (1.25, 3, 5.07494, 7.9, 9.41, 13.07):
        gamma = 1-1/p
        kappa = (p-1)*(p+1)**(-1-1/p)
        for mask in range(1 << 8):
            cells = [(mask >> j)&1 for j in range(8)]
            for scale in range(1, 9):
                fee = sum(gamma*(1-(1-sum(cells[j+1:scale])/scale)**p)
                          for j in range(scale) if not cells[j])
                assert fee <= kappa*scale+1e-12
                for d in (1/8, 3/20, 1/6):
                    eta = min(log(2)/(p-1), d/gamma)
                    delta = min(log(2)*sum(cells[j:])+d*(j-sum(cells[:j]))
                                for j in range(9))
                    assert eta*fee <= delta+1e-12
                    count += 1
    print("angular comparisons at grid cutoffs:", count, "pass")


if __name__ == "__main__":
    symmetric_example()
    synthetic_flows()
    endpoint_identity()
    angular_checks()
