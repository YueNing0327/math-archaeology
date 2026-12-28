"""Finite integer checks of the star coefficient in ring-gap-star.md.

The measured side uses the non-cyclic action in ring-slope-upper.md (2),
not the sparse recursion, the tree decomposition or a star projection.
Run with python -B verify_ring_gap_star.py; no third-party dependencies.
"""
from functools import lru_cache
from itertools import combinations
from math import comb, prod
from typing import NamedTuple


class Letter(NamedTuple):
    n: int
    j: int


def substitute(tree):
    """B[n,j] = ad_X^(n-j) ad_D^j [X,E], with D = E - ratio * X."""
    if isinstance(tree, Letter):
        result = ("X", "E")
        for generator in "D" * tree.j + "X" * (tree.n - tree.j):
            result = (generator, result)
        return result
    return substitute(tree[0]), substitute(tree[1])


def words(tree):
    """Signed associative expansion, keeping multiplicities."""
    if isinstance(tree, Letter):
        yield (tree,), 1
        return
    for left, first in words(tree[0]):
        for right, second in words(tree[1]):
            yield left + right, first * second
            yield right + left, -first * second


@lru_cache(None)
def depth(tree):
    return 1 if isinstance(tree, str) else depth(tree[0]) + depth(tree[1])


def make_evaluator(generators, order):
    """Coordinates are (constant, slope); values are in Z[eps]/eps^(order+1)."""
    zero = (0,) * (order + 1)

    @lru_cache(None)
    def evaluate(tree, coordinates):
        if len(coordinates) != depth(tree) + 1:
            raise ValueError("wrong arity")
        result = [0] * (order + 1)
        if isinstance(tree, str):
            (x, u), (y, v) = coordinates
            for power, coefficient in generators[tree]:
                for k in range(min(power, order) + 1):
                    result[k] += (coefficient * comb(power, k)
                                  * (x - y) ** (power - k) * (u - v) ** k)
            return tuple(result)

        for (f, g), sign in ((tree, 1), (tree[::-1], -1)):
            r = depth(f)
            for i in range(depth(g) + 1):
                left = evaluate(f, coordinates[i:i + r + 1])
                if left == zero:
                    continue
                right = evaluate(g, coordinates[:i + 1] + coordinates[i + r + 1:])
                if i:
                    reverse = evaluate(g, coordinates[:i] + coordinates[i + r:])
                    right = tuple(a - b for a, b in zip(right, reverse))
                if right == zero:
                    continue
                for j, a in enumerate(left):
                    if a:
                        for k in range(order - j + 1):
                            result[j + k] += sign * a * right[k]
        return tuple(result)

    return evaluate


def check_pair(f, g, center):
    # Polynomials are tuples of (exponent, coefficient), sorted by exponent.
    def value(poly):
        return sum(coefficient * center ** power for power, coefficient in poly)

    def derivative(poly):
        return sum(power * coefficient * center ** (power - 1)
                   for power, coefficient in poly)

    ratio, remainder = divmod(value(g), value(f))
    wronskian = value(f) * derivative(g) - value(g) * derivative(f)
    low_power, low_coefficient = f[0]
    if remainder or not ratio or not wronskian or low_power >= g[0][0]:
        raise ValueError("test needs integer ratio, regular center and ordered generators")
    generators = {"X": f, "E": g, "D": g + tuple((p, -ratio * a) for p, a in f)}
    A, B, C, D, H = (Letter(0, 0), Letter(1, 0), Letter(1, 1),
                     Letter(2, 1), Letter(2, 2))
    examples = (H, (A, B), (B, C), (C, (A, B)), ((B, C), D), ((A, B), (A, C)))
    tag_sets = ((2, -5, 12, 6, -3), (-1, 7, 2, -11, 5))
    gap_count = 0
    for tree in examples:
        terms = tuple(words(tree))
        first_word = terms[0][0]
        t = len(first_word)
        order = t + low_power * sum(letter.j for letter in first_word)
        plain = substitute(tree)
        r = depth(plain)
        evaluate = make_evaluator(generators, order)
        slopes = (2, -3, 5, -7)[:t]
        points = tuple((0, u) for u in slopes) + ((center, 0),)

        for tags in tag_sets:
            tags = tags[:t + 1]
            measured = 0
            # The first nonzero site is fixed at position zero. The extra
            # endpoint r+1 counts the final gap after the center.
            for rest in combinations(range(1, r + 1), t):
                positions = (0,) + rest + (r + 1,)
                coordinates = [(0, 0)] * (r + 1)
                weight = 1
                for a, point in enumerate(points):
                    coordinates[positions[a]] = point
                    weight *= tags[a] ** (positions[a + 1] - positions[a] - 1)
                coefficients = evaluate(plain, tuple(coordinates))
                if any(coefficients[:-1]):
                    raise ArithmeticError("early term", f, g, tree, positions, coefficients)
                measured += weight * coefficients[-1]
                gap_count += 1

            # The predicted side uses only the ordinary word expansion.
            expected = sum(sign * prod(
                wronskian * (-value(f)) ** (n - j) * (-ratio * low_coefficient) ** j
                * slopes[a] ** (1 + low_power * j) * (tags[a] - tags[a - 1]) ** (n + 1)
                for a, (n, j) in enumerate(word)) for word, sign in terms)
            if measured != expected or not expected:
                raise ArithmeticError("leading term", f, g, tree, tags, measured, expected)
        evaluate.cache_clear()
    comparisons = len(examples) * len(tag_sets)
    print(f"f={f} g={g} center={center} ratio={ratio}: "
          f"{comparisons} nonzero leading coefficients, {gap_count} weighted gaps OK")
    return comparisons, gap_count


if __name__ == "__main__":
    checks = [check_pair(((2*b, 1),), ((2*m, 1),), 1)
              for b, m in ((1, 2), (2, 5), (3, 4), (4, 7))]
    checks.append(check_pair(((4, 2), (6, -1)), ((6, 1), (8, 3)), 2))
    print("Total: %d leading coefficients, %d weighted gaps OK" %
          tuple(sum(column) for column in zip(*checks)))
