"""Exact checks for cycles.md (Python 3.11+, no third-party packages).

    python -B kempe/observability/cycles.py
    python -B kempe/observability/cycles.py 99 9
    python -B kempe/observability/cycles.py 12 3 --check
    python -B kempe/observability/cycles.py 63 9 --epsilon 1/10 --gain 1/100000

b is the total number of known linear measurements, including the global
weighted sum. All responses are squared. A comparison with the best forest
does NOT assert that the equal-weight cycle optimizes over all budgets.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations
from math import factorial, lcm, pi, prod, sin

if __package__:
    from . import chain, tree
else:
    import chain
    import tree


# All integer n for which the equal-weight cycle strictly beats every forest.
# Intervals are inclusive. A gap is a strict loss, not a tie.
WINS = {
    1: ((3, None),),
    3: ((7, None),),
    5: ((16, None),),
    7: ((31, 33), (36, None)),
    9: ((85, 87), (92, 98), (100, None)),
}
CUTOFF = 200


def validate(n, b):
    if type(n) is not int or type(b) is not int or n < 3 or not 1 <= b < n:
        raise ValueError("Need a cycle of n >= 3 stations with 1 <= b < n")


def forest_value(n, b):
    """Exact 1/J_b(C_n) for unit station masses and unit edge lengths."""
    validate(n, b)
    q, r = divmod(n, b)
    return F(12, (b-r)*q*(q*q-1) + r*(q+1)*q*(q+2))


def mode(n, b):
    """Fourier index of the (b+1)-st smallest eigenvalue, including zero."""
    validate(n, b)
    return (b+1)//2


def sturm_compare(n, b):
    """Sign of equal-cycle response minus best forest, by integer arithmetic.

    Write j=2 ceil(b/2), z=2-n/J_b=A/B. The equal cycle wins exactly if
    z>2 cos(j*pi/n). For j<n compare with the tridiagonal path adjacency
    eigenvalues 2 cos(i*pi/n), i=1..n-1. The recurrence is the list of
    leading minors of A*I - B*adjacency. Its sign changes (zeros skipped)
    count eigenvalues strictly greater than z. If the last minor vanishes,
    the next eigenvalue in descending order is z. For j=n use cos(pi)=-1.
    """
    j = 2*mode(n, b)
    z = 2-n*forest_value(n, b)
    if j == n:
        return int(z > -2)-int(z < -2)
    a, square = z.numerator, z.denominator**2
    previous, current, last_sign, changes = 0, 1, 1, 0
    for _ in range(1, n):
        previous, current = current, a*current-square*previous
        if current:
            new_sign = 1 if current > 0 else -1
            changes += int(last_sign != new_sign)
            last_sign = new_sign
    if j <= changes:
        return -1
    return 0 if not current and changes+1 == j else 1


def compare(n, b):
    """Exact sign for arbitrary integer n,b. See verify_tails for the bounds."""
    validate(n, b)
    if b not in WINS:
        return -1
    if n >= CUTOFF:
        return 1
    return sturm_compare(n, b)


def show(n, b):
    h = mode(n, b)
    value = forest_value(n, b)
    result = compare(n, b)
    if n == 12 and h in (1, 2):
        formula = "(2-sqrt(3))/12" if h == 1 else "1/12"
    else:
        formula = f"4*sin(pi*{h}/{n})^2/{n}"
    # Only this optional display uses floating point.
    try:
        approx = 4*sin(pi*(h/n))**2/n
        display = f" (~{approx:.12g})" if approx else ""
    except OverflowError:
        display = ""
    relation = {-1: "<", 0: "=", 1: ">"}[result]
    print(f"n={n}, b={b}, r={b-1}: equal {formula}{display} {relation} forest {value}")


def pi_bound(terms):
    # pi/4=atan(1/2)+atan(1/3). Truncate both alternating series after
    # 'terms' terms: an even number gives a lower bound, odd an upper.
    return 4*sum(F((-1)**i, (2*i+1)*d**(2*i+1))
                 for i in range(terms) for d in (2, 3))


def verify_tails():
    """Verify constants in the all-n estimates; no large-n sampling.

    x=n/b>1, d=x-floor(x), H=12J_b/b.
    H=x^3-x+d(1-d)(3x+1-2d) is in [x^3-x,x^3):
    0<=d(1-d)<=1/4 and 3x+1<4x. For j=2 ceil(b/2),
    ratio = J_b * 4 sin^2(pi*j/(2n)) / n < (pi*j/b)^2 / 12.
    If b even or b>=11, j/b <= 12/11. For the other b and n>=200 use
    sin^2(y) >= y^2*(1-y^2/3), since sin(y)>=y-y^3/6 >=0 on [0,pi/2].
    The lower bound below is increasing with n, hence use n=200.
    """
    low, high = F(314, 100), F(22, 7)
    assert low < pi_bound(4) < pi_bound(5) < high
    assert high**2/12 < 1
    assert (high*F(12, 11))**2/12 == F(48, 49) < 1
    assert set(WINS) == {1, 3, 5, 7, 9}
    for b in WINS:
        j = b+1
        lower = ((low*F(j, b))**2/12 * (1-F(b, CUTOFF)**2)
                 * (1-(high*F(j, CUTOFF))**2/12))
        assert lower > F(101, 100), (b, lower)
    print("Tails: even b or b >= 11: ratio < 48/49;"
          " b = 1,3,5,7,9 and n >= 200: ratio > 101/100.")


def sine_bracket_compare(n, b):
    """Independent rational interval check, including y=pi/2.

    For speed, enclose pi by two consecutive decimals at 16 places using
    the arctangent bounds. Bound each term separately; the upper endpoint
    of the argument may exceed pi/2 so do not assume monotonicity there.
    """
    scale = 10**16
    digit = 31415926535897932
    h = mode(n, b)
    lo = F(digit*h, n*scale)
    hi = F((digit+1)*h, n*scale)
    left = right = F(0)
    for i in range(11):
        k = 2*i+1
        low_term = lo**k/factorial(k)
        high_term = hi**k/factorial(k)
        if i % 2:
            left -= high_term
            right -= low_term
        else:
            if i != 10:             # 10 terms below; 11 terms above
                left += low_term
            right += high_term
    assert 0 < left < right
    test = forest_value(n, b)
    if 4*left**2/n > test:
        return 1
    if 4*right**2/n < test:
        return -1
    raise AssertionError(("inconclusive sine interval", n, b))


def verify_finite():
    assert (F(31415926535897932, 10**16) < pi_bound(28)
            < pi_bound(29) < F(31415926535897933, 10**16))
    count = 0
    for b, intervals in WINS.items():
        for n in range(max(3, b+1), CUTOFF):
            expected = 1 if any(lo <= n and (hi is None or n <= hi)
                                for lo, hi in intervals) else -1
            assert sturm_compare(n, b) == expected, (n, b, expected)
            assert sine_bracket_compare(n, b) == expected, (n, b, expected)
            count += 1
    assert count == 969
    print("Finite part: 969 comparisons, integer Sturm and rational sine bounds agree.")
    for b, intervals in WINS.items():
        print(f"  b={b}: wins at n =", ", ".join(
            f"{lo}..{hi}" if hi is not None else f"{lo}+" for lo, hi in intervals))


def signs_at(masses, lengths, weights, level):
    """Exact inertia of L - level*diag(masses), including the closing edge."""
    n = len(masses)
    assert sum(weights) == 1 and min(weights) >= 0
    matrix = [[-level*F(masses[i]) if i == j else F(0)
               for j in range(n)] for i in range(n)]
    for i, (length, weight) in enumerate(zip(lengths, weights, strict=True)):
        j = (i+1) % n
        conductance = F(weight)/F(length)**2
        matrix[i][i] += conductance
        matrix[j][j] += conductance
        matrix[i][j] -= conductance
        matrix[j][i] -= conductance
    return tree.inertia(matrix)


def at_index(signs, b):
    """Compare the (b+1)-st smallest eigenvalue with the inertia threshold."""
    neg, zero, _ = signs
    return -1 if neg > b else 1 if neg+zero <= b else 0


def verify_twelve():
    forest = (F(1, 143), F(1, 35), F(1, 15), F(1, 8))
    for b, threshold in enumerate(forest, 1):
        assert forest_value(12, b) == threshold
        assert chain.design(12, b-1).gamma2 == threshold
        # For h=1 compare (2-sqrt(3))/12 with threshold by exact squaring.
        if b <= 2:
            delta = 2-12*threshold
            assert delta > 0 and delta**2 != 3
            expected = 1 if delta**2 > 3 else -1
        else:
            expected = 1 if F(1, 12) > threshold else -1
        signs = signs_at([1]*12, [1]*12, [F(1, 12)]*12, threshold)
        assert at_index(signs, b) == sturm_compare(12, b) == expected == (-1)**(b+1)


def best_forest(masses, lengths, b):
    """Try every opened cycle with the exact path DP. Edge i joins i to i+1 mod n."""
    n = len(masses)
    validate(n, b)
    assert len(lengths) == n and min(lengths) > 0
    best = None
    for start in range(n):
        order = [(start+i) % n for i in range(n)]
        design = chain.design(n, b-1, masses=[masses[i] for i in order],
                              lengths=[lengths[i] for i in order[:-1]])
        if best is None or design.gamma2 > best[0]:
            weights = [F(0)]*n
            for i, w in zip(order[:-1], design.weights, strict=True):
                weights[i] = w
            best = design.gamma2, tuple(weights)
    return best


def enumerate_cuts(masses, lengths, b):
    """Independent reference: price every set of b missing edges by pair distances."""
    n = len(masses)
    best = None
    for cuts in combinations(range(n), b):
        cost = F(0)
        for start, end in zip(cuts, (*cuts[1:], cuts[0]+n)):
            nodes = range(start+1, end+1)
            total = sum(F(masses[i % n]) for i in nodes)
            for i, j in combinations(nodes, 2):
                dist = sum(F(lengths[k % n]) for k in range(i, j))
                cost += F(masses[i % n])*F(masses[j % n])*dist**2/total
        best = cost if best is None else min(best, cost)
    return 1/best


def verify_weighted():
    forests = trials = even = 0
    for n in range(3, 8):
        for seed in (0, 1, 2):
            masses = tuple(F(1+seed*(i+3) % 5, 1+seed*i % 3) for i in range(n))
            lengths = tuple(F(1+seed*(i+1) % 7, 1+seed*(2*i+3) % 5) for i in range(n))
            for b in range(1, n):
                level, solution = best_forest(masses, lengths, b)
                assert solution.count(0) == b
                assert enumerate_cuts(masses, lengths, b) == level
                assert at_index(signs_at(masses, lengths, solution, level), b) == 0
                if seed == 0:
                    assert level == forest_value(n, b)
                forests += 1
                for run in range(6):
                    raw = [1 + (i*i+seed*i+1)*run % 11 for i in range(n)]
                    budget = [F(x, sum(raw)) for x in raw]
                    sign = at_index(signs_at(masses, lengths, budget, level), b)
                    if b % 2 == 0:
                        assert sign == -1
                        even += 1
                    if run == seed == 0:
                        assert sign == sturm_compare(n, b)
                    trials += 1
    # Odd b need not favor a full cycle. A closing edge of length 12 can
    # be replaced by allocating 11/144 of its budget to each of 11 unit
    # edges: Cauchy-Schwarz preserves the energy lower bound and saves cost.
    n, b = 12, 3
    lengths = [1]*11+[12]
    level, solution = best_forest([1]*n, lengths, b)
    assert level == F(1, 15) and solution[-1] == 0 and F(11*11, 144) < 1
    assert at_index(signs_at([1]*n, lengths, solution, level), b) == 0
    assert at_index(signs_at([1]*n, lengths, [F(1, 12)]*n, level), b) == -1
    print(f"Rational examples: {forests} forest optima (DP vs cuts); "
          f"{trials} positive budgets, {even} even-b strict losses.")
    print("Long closing edge (n=12, b=3, length=12): forest 1/15; equal budget loses.")


def cycle_inertia(weights, level):
    """Inertia of L(weights)-level*I on the unit cycle, without a dense matrix.

    Scale to integers; retain the first three coefficients of each leading
    minor after adding z*I. Its lowest-degree nonzero coefficient gives the
    pivot sign for infinitesimal z>0. Hence variations count STRICT negatives
    even if some minors vanish. Proper leading submatrices have nullity <= 1
    by the path recurrence; the complete cycle has nullity <= 2.
    """
    w = tuple(map(F, weights))
    t = F(level)
    n = len(w)
    if n < 3 or min(w) <= 0:
        raise ValueError("Fast cycle inertia requires n >= 3 and positive weights")
    scale = lcm(t.denominator, *(v.denominator for v in w))
    a = [int(scale*v) for v in w]
    diag = [a[i]+a[i-1]-int(scale*t) for i in range(n)]

    def path_minors(first, stop):
        older = (0, 0, 0)
        current = (1, 0, 0)
        for i in range(first, stop):
            x, y, z = current
            u, v, r = older
            d, sq = diag[i], a[i-1]**2
            older, current = current, (d*x-sq*u, d*y+x-sq*v, d*z+y-sq*r)
            yield current

    leading = list(path_minors(0, n))
    inner = list(path_minors(1, n-1))[-1]
    # In det(L-tI+zI), additional permutations through the closing edge
    # are its transposition (with inner minor) and the two oriented tours.
    closing = 2*prod(a)
    leading[-1] = tuple(x-a[-1]**2*y-(closing if j == 0 else 0)
                        for j, (x, y) in enumerate(zip(leading[-1], inner)))
    nullity = next(j for j, value in enumerate(leading[-1]) if value)
    negative = 0
    previous = True  # empty principal determinant = 1
    for terms in leading:
        positive = next(value > 0 for value in terms if value)
        negative += int(positive != previous)
        previous = positive
    return negative, nullity, n-negative-nullity


def balanced_sizes(n, b):
    validate(n, b)
    q, r = divmod(n, b)
    return (q+1,)*r + (q,)*(b-r)


def perturbation_weights(n, b, epsilon):
    """Normalized cycle weights; each block ends with a bridge including wrap."""
    sizes = balanced_sizes(n, b)
    eps = F(epsilon)
    if b < 3 or not b % 2 or min(sizes) < 2 or eps <= 0:
        raise ValueError("Need odd b >= 3, n >= 2b, epsilon > 0")
    cost = 1/forest_value(n, b)
    four_s = sum((h-1)**2 for h in sizes)
    raw = []
    for h in sizes:
        block_cost = F(h*(h*h-1), 12)
        scale = 1-eps*b*(h-1)**2/(four_s*block_cost)
        if scale <= 0:
            raise ValueError("Epsilon too large: an internal budget is nonpositive")
        raw.extend(scale*F(j*(h-j), 2) for j in range(1, h))
        raw.append(eps)
    assert len(raw) == n and sum(raw) == cost and min(raw) > 0
    return tuple(v/cost for v in raw)


def restricted_positive(weights, sizes, level):
    """Test strict positivity on the *original* block zero-sum space.

    The columns e_i-e_(i+1), leaving out each block's last edge, form a
    basis, not an orthonormal one. Restrict the entire L-level*I, including
    the identity term, then eliminate by rational Schur complements.
    """
    w = tuple(map(F, weights))
    t = F(level)
    n = len(w)
    if min(sizes) < 1 or sum(sizes) != n or n < 3:
        raise ValueError("Sizes must partition the cycle")
    positions = []
    start = 0
    for h in sizes:
        positions.extend(range(start, start+h-1))
        start += h

    def entry(i, j):
        if i == j:
            return w[i-1]+w[i]-t
        if (i-j) % n == 1:
            return -w[j]
        if (j-i) % n == 1:
            return -w[i]
        return F(0)

    # Sparse upper triangle of D^T (L-tI) D. Only offsets 0,1,2 and
    # their negatives modulo n can contribute before elimination.
    matrix = {i: {} for i in positions}
    for i in positions:
        for j in {(i+d) % n for d in range(-2, 3)}:
            if j >= i and j in matrix:
                value = entry(i, j)+entry(i+1, j+1)-entry(i, j+1)-entry(i+1, j)
                if value:
                    matrix[i][j] = value
    for i in positions:
        row = matrix.pop(i)
        pivot = row.pop(i, F(0))
        if pivot <= 0:
            return False
        for j, a in row.items():
            for k, c in row.items():
                if k >= j:
                    matrix[j][k] = matrix[j].get(k, F(0))-a*c/pivot
    return True


def perturbation_result(n, b, epsilon, gain):
    """gain is a relative increment in squared response over 1/J_b."""
    w = perturbation_weights(n, b, epsilon)
    threshold = forest_value(n, b)*(1+F(gain))
    inertia = cycle_inertia(w, threshold)
    restricted = restricted_positive(w, balanced_sizes(n, b), threshold)
    return threshold, inertia, restricted


def verify_perturbations():
    # Independently check the fast implementation at singular, nonsingular
    # and vanishing-intermediate-minor examples. Both positive and negative
    # outcomes of the restricted test are also checked against dense inertia.
    count = 0
    for n in range(3, 13):
        for run in range(3):
            raw = [1+(i*i+i+1)*run % 7 for i in range(n)]
            w = [F(x, sum(raw)) for x in raw]
            for level in (F(0), F(1, n), F(2, n), F(3, n), F(4, n), w[-1]+w[0]):
                assert cycle_inertia(w, level) == signs_at([1]*n, [1]*n, w, level)
                count += 1
    for n in (9, 10, 12):
        sizes = balanced_sizes(n, 3)
        w = perturbation_weights(n, 3, F(1, 10))
        for gain in (0, F(1, 10000), F(1, 2)):
            # Different basis: subtract the last station of each block.
            level = (1+gain)*forest_value(n, 3)
            vectors = []
            start = 0
            for h in sizes:
                for i in range(start, start+h-1):
                    vectors.append([int(j == i)-int(j == start+h-1) for j in range(n)])
                start += h
            matrix = [[sum(w[j-1]*(a[j]-a[j-1])*(c[j]-c[j-1])
                           for j in range(n)) - level*sum(x*y for x, y in zip(a, c))
                       for c in vectors] for a in vectors]
            assert restricted_positive(w, sizes, level) == (tree.inertia(matrix)[:2] == (0, 0))
    print(f"Fast inertia vs dense: {count} cases; restricted forms via two bases: 9.")

    # n, b, epsilon denominator, relative gain denominator, equal-vs-forest sign
    cases = ((12, 3, 2, 100, 1), (39, 7, 20, 100000, 1),
             (61, 9, 100, 1000000, -1), (63, 9, 10, 100000, -1),
             (81, 9, 2, 1000, -1), (99, 9, 2, 1000, -1),
             (99, 11, 4, 10000, -1))
    for n, b, denom, gain_denom, sign in cases:
        eps, gain = F(1, denom), F(1, gain_denom)
        sizes = balanced_sizes(n, b)
        # Sufficient first-order gap: 4*sin(pi/(2*b))^2 > b/S.
        four_s = sum((h-1)**2 for h in sizes)
        lower, upper = F(314, 200*b), F(22, 14*b)
        assert 4*lower**2*(1-upper**2/3) > F(4*b, four_s)
        assert sturm_compare(n, b) == sign
        level, inertia, restricted = perturbation_result(n, b, eps, gain)
        assert inertia == (b, 0, n-b) and restricted
        w = perturbation_weights(n, b, eps)
        assert cycle_inertia(w, forest_value(n, b)) == (b, 0, n-b)
        if (n, b) == (63, 9):
            block = tuple(F(279*x, 280*252) for x in (3, 5, 6, 6, 5, 3)) + (F(1, 2520),)
            assert w == block*9 and level == F(100001, 25200000)
        print(f"n={n}, b={b}, epsilon={eps}, relative gain > {gain}: "
              f"level {level}, inertia {inertia}, fixed block sums PASS")


def check():
    if not __debug__:
        raise RuntimeError("Checks require assertions; run without -O.")
    verify_twelve()
    verify_tails()
    verify_finite()
    verify_weighted()
    verify_perturbations()
    print("PASS. The rational examples are checks, not a proof of the parity theorem.")


if __name__ == "__main__":
    parser = ArgumentParser(description="Unit cycle: n stations, b known linear measurements")
    parser.add_argument("n", nargs="?", type=int)
    parser.add_argument("b", nargs="?", type=int, help="b=r+1, not the extra-prior count r")
    parser.add_argument("--check", action="store_true", help="also run exact self-tests")
    parser.add_argument("--epsilon", type=F, help="bridge budget before normalization")
    parser.add_argument("--gain", type=F, help="test relative gain in squared response")
    args = parser.parse_args()
    if (args.n is None) != (args.b is None):
        parser.error("Supply n and b together")
    if args.gain is not None and (args.epsilon is None or args.gain < 0):
        parser.error("Use --gain >= 0 with --epsilon")
    if args.epsilon is not None and args.n is None:
        parser.error("Use --epsilon with n and b")
    if args.n is None:
        for index in range(1, 5):
            show(12, index)
    else:
        try:
            show(args.n, args.b)
            if args.epsilon is not None:
                level, inertia, fixed = perturbation_result(
                    args.n, args.b, args.epsilon, args.gain or 0)
                print("Block sizes:", balanced_sizes(args.n, args.b))
                print("Test level:", level, "inertia (negative,zero,positive):", inertia)
                print("Strictly above with freely chosen priors:", at_index(inertia, args.b) > 0)
                print("Strictly above with original block sums:", fixed)
        except ValueError as exc:
            parser.error(str(exc))
    if args.check or args.n is None:
        check()
