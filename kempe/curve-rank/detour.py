"""Exact-arithmetic checks for detour.md, no third-party imports.

Run: python -B kempe/curve-rank/detour.py
The small rational balls certify continuation, not a floating-point rank test.
"""
from fractions import Fraction
from math import isqrt
from itertools import combinations


def polynomial_sum(*terms):
    return [sum(coefficients[i] for coefficients in terms if i < len(coefficients))
            for i in range(max(map(len, terms)))]


def product(left, right):
    answer = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            answer[i+j] += a*b
    return answer


def scale(factor, coefficients):
    return [factor*x for x in coefficients]


def evaluate(coefficients, point):
    value = 0
    for element in reversed(coefficients):
        value = value*point + element
    return value


def divide_linear(coefficients, point):
    """Quotient by t - point, discarding the constant remainder."""
    work = coefficients[:]
    for i in range(len(work)-1, 0, -1):
        work[i-1] += work[i]*point
    return work[1:]


def inverse_norm(columns):
    size = len(columns)
    rows = [[Fraction(element) for element in row] +
            [Fraction(i == j) for j in range(size)]
            for i, row in enumerate(zip(*columns))]
    for j in range(size):
        pivot = next(i for i in range(j, size) if rows[i][j])
        rows[pivot], rows[j] = rows[j], rows[pivot]
        rows[j] = scale(1/rows[j][j], rows[j])
        for i in range(size):
            if i != j:
                rows[i] = polynomial_sum(rows[i], scale(-rows[i][j], rows[j]))
    return max(sum(abs(row[j]) for row in rows) for j in range(size, 2*size))


def chord_square(A, B):
    """Frobenius norm squared of tA odot B - A odot tB."""
    tA, tB = [0] + A, [0] + B
    A, B = A + [0], B + [0]
    size = len(A)
    matrix = [[Fraction(tA[i]*B[j] + tA[j]*B[i] - A[i]*tB[j] - A[j]*tB[i], 2)
               for j in range(size)] for i in range(size)]
    for k in range(2*size-1):
        assert sum(row[k-i] for i, row in enumerate(matrix) if 0 <= k-i < size) == 0
    return sum(x*x for row in matrix for x in row)


def event(c, A, B):
    """An approximate center in Q, with a rigorous residual and inverse bound."""
    F, G = scale(2, A), scale(Fraction(-1, 2), B)
    M = polynomial_sum(F, G)
    twice_P = product([-c, 1], M)
    square = evaluate(A, c)*evaluate(B, c)
    root = Fraction(isqrt(square << 120), 1 << 60)
    beta = (root - evaluate(F, c))/evaluate(M, c)
    Y = polynomial_sum(F, scale(beta, M))
    X = divide_linear(polynomial_sum(scale(-1-2*beta, F), scale(-beta**2, M)), c)
    residual = polynomial_sum(product(twice_P, X), product(Y, Y), product(F, G))
    linearization = [product([0]*i + [1], factor) + [0]*(5-i-len(factor))
                     for factor, n in ((twice_P, 2), (scale(2, Y), 3)) for i in range(n)]
    inverse_bound = inverse_norm(linearization)
    norm = sum(map(abs, X + Y))
    error = sum(map(abs, residual))
    square_norm = chord_square(A, B)
    print(f"c={c}: D^2={square_norm}; center norm <= {norm.__ceil__()}; "
          f"inverse norm <= {inverse_bound.__ceil__()}; residual <= 2^-45")
    assert norm < 2**8 and inverse_bound < 2**8 and error < Fraction(1, 2**45)
    return square_norm


def certificate():
    first = event(-4, [3, -4, 1], [-5, -4, 1])
    second = event(0, [-9, 0, 1], [-25, 0, 1])
    assert (first, second) == (1600, 256)
    delta = Fraction(1, 2**64)
    speed = 2**30
    isolation = min(Fraction(1, 2**7 * sum(6**(2*j) for j in range(4))),
                    Fraction(1, 2*37**6))
    assert isolation == Fraction(1, 2*37**6)
    assert 24*12**6 < 2**27
    # Residual, perturbation of derivative, contraction into the ball.
    assert (Fraction(1, 2**45) + 2*2**11*delta*2**8 +
            4*delta**2*2**16 + 2*2**14*delta <= 2**21*delta)
    assert 2*2**11*delta + 8*delta**2*2**9 + Fraction(2, 2**12) <= Fraction(1, 2**10)
    assert 2**29*delta + Fraction(1, 4*2**12) < Fraction(1, 2**12)
    for parameter, rate in (("time", 1), ("u", delta)):
        # Both P and Q have derivative bounded by 2^10 times rate.
        derivative_P = 2**10 * rate
        derivative_h = 16 * delta**2
        derivative_FG = 2**15 if parameter == "time" else 0
        assert (2*derivative_P*2**9 + derivative_h*2**18 + derivative_FG
                <= 2**21 * rate)
        derivative_solution = 2**30 * rate
        h = 4*delta**2
        correction_derivative = (
            derivative_h * (2*2**10*2**9 + 2**18) +
            h*(2*derivative_P*2**9 + 2*2**10*derivative_solution +
               2*2**9*derivative_solution) +
            2*h*derivative_h*2**18 + h*h*2*2**9*derivative_solution)
        assert correction_derivative <= 2**47*delta**2
    w = delta + 2*delta**2
    assert 2*w**2*2**14 + 2**47*delta**2 < delta
    assert 16-2**19*delta > 15 and 82*delta < isolation
    total = 0
    for length in (40, 16):
        duration = 4*delta*(length+1)/speed
        assert duration <= delta
        assert (w*(length+2**19*delta) + 2*w**2*2**14 + 2**47*delta**2
                <= delta*(length+1))
        assert 2*delta*(length+1)/duration + 2**23 <= speed
        total += duration
    assert speed*total == 232*delta
    ratio = isolation / (2*speed*total)
    assert ratio > 1_000_000
    print(f"single-window / optimum > {ratio.numerator//ratio.denominator:,}")


def check_coloring(count):
    """Enumerate all unordered balanced colorings and the cheap-step graph."""
    d = count + 1
    universe = frozenset(range(2*d))

    def canonical(red):
        # Always call the color of root 2*d-2 red.
        return red if 2*d-2 in red else universe-red

    colorings = {canonical(frozenset(group)) for group in combinations(universe, d)}
    start = frozenset(2*i + i % 2 for i in range(d))
    end = canonical(frozenset((j-2) % (2*d) for j in start))
    assert end != start
    assert start ^ end == frozenset(range(2*count))
    assert all(len(group & {2*i, 2*i+1}) == 1
               for group in (start, end) for i in range(d))
    costs = {start: 0}
    for i in range(count):
        pair = {2*i, 2*i+1}
        groups = {}
        for red in colorings:
            # On the other roots the reference color is still present.
            groups.setdefault(red-pair, []).append(red)
        for cluster in groups.values():
            assert len(cluster) <= 2
            if len(cluster) == 2:
                left, right = cluster
                assert left ^ right == pair
                for origin, target in ((left, right), (right, left)):
                    if origin in costs:
                        costs[target] = min(costs.get(target, d), costs[origin]+1)
    assert costs[end] == count
    print(f"N={count}: {len(colorings)} partitions, minimum cheap steps = {costs[end]}")


if __name__ == "__main__":
    certificate()
    for number in (2, 4, 6, 8):
        check_coloring(number)
