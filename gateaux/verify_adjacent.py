"""Exact checks for adjacent.md and adjacent-counterexample.md (stdlib only).

For the example with threshold 3 the second grid has 2**35 cells; we
check it using its exact intervals, not a sampled picture or a full array.
"""

from collections import Counter
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Checks require assertions enabled")


def amplitude(c, previous=1):
    a = 4
    while a < max(2*c + 2, 4*previous**3):
        a *= 2
    return a


def first_grid(A, B):
    """Construct g_1 at every fine mesh point, scaled horizontally by B."""
    assert A % 4 == 0 and B % (2*A) == 0
    h = [A if i < B // 4 or i >= 3 * B // 4 else -A for i in range(B)]
    g = []
    for i in range(B):
        if abs(i-B//4) <= A:
            g.append(B//4-i)
        elif abs(i-3*B//4) <= A:
            g.append(i-3*B//4)
        else:
            g.append((A+i%2) * (1 if h[i] > 0 else -1))
    slopes = [B*(g[(i+1)%B]-x) for i, x in enumerate(g)]
    jumps = [i for i in range(B) if slopes[i-1] != slopes[i]]
    assert all(abs(s) == B for s in slopes)
    assert all(abs(g[i]) >= A for i in jumps)
    assert all(g[i] == g[-i] == -g[(i+B//2)%B] for i in range(B))
    # Every h_1 jump is a grid point. Each error is affine with fixed sign
    # in a cell, so the trapezoid area of its absolute value is exact.
    twice = 0
    for i, u in enumerate(h):
        l, r = g[i] - u, g[(i+1)%B] - u
        assert l * r >= 0
        twice += abs(l) + abs(r)
    cost = Q(twice, 2*B)
    assert cost == Q(2*A*A, B) + Q(B-4*A, 2*B) <= Q(3, 4)
    assert len(jumps) == B - 2 * (2 * A + 1)
    print(f"g1: {B} cells, {len(jumps)} vertices, L1 error {cost}")
    return g, jumps


def check_segments(A, B, C, g, jumps):
    """Check the complete first pair, including the NEXT layer's bridges."""
    err = Q(1, 4)
    assert C >= 4 * B**3 and err == Q(3, 4) * Q(1, 3)
    gap = []
    for i, v in enumerate(jumps):
        w = jumps[i+1] if i+1 < len(jumps) else jumps[0]+B
        length = Q(w-v, B)
        cells = length*C - 2*B
        assert cells.denominator == 1 and cells > 0 and cells % 2 == 0
        gap.append(w-v)
        # Linear extrapolation to either end is exact on this segment.
        assert abs(g[w % B] - g[v]) == B * length
        assert min(abs(g[w % B]), abs(g[v])) >= A
        # Near the closest corner |s| <= B/C; on the rest |s| <= length/2.
        s = length/2
        assert s <= Q(1, 2)
        mismatch = max(2*B*Q(B, C), s)
        assert mismatch + (1+s)*err <= Q(7, 8)
    assert sum(gap) == B
    print("g1: spacings (mesh units -> count)", dict(Counter(gap)))


def compressed_layers(c_values):
    """Between jumps, count all teeth, corners and exact L1 areas by length."""
    A = amplitude(c_values[0])
    lengths = Counter({A//2: 2})
    for stage, c in enumerate(c_values[1:], 1):
        B = amplitude(c, A)
        assert B % (2 * A) == 0
        J = sum(lengths.values())
        counts = Counter()
        for m, multiplicity in lengths.items():
            outside = m*(B//A)-2*A
            assert outside > 0 and outside % 2 == 0
            # Slopes agree at both joins with the straight bridge.
            # Consecutive interior corners stand one grid unit apart.
            # Across a bridge, two opposite peaks are 2A+2 units apart.
            counts[1] += multiplicity*(outside-2)
            counts[2*A+2] += multiplicity
        assert sum(m*k for m, k in counts.items()) == B
        assert J <= A and sum(counts.values()) == B-(2*A+1)*J
        cost = Q(J*A*A, B) + Q(B-2*A*J, 2*B)
        assert cost <= Q(3, 4)
        assert 2*A*Q(A, B) <= Q(1, 2)
        assert (A-Q(7, 8))/Q(3, 2) > c_values[stage-1]
        print(f"stage {stage}: A=2^{A.bit_length()-1}, B=2^{B.bit_length()-1}, L1 error <= 3/4")
        A, lengths = B, counts


def check_first_pair():
    """Check the constant-threshold example including the infinite tail bounds."""
    # c_k = 3; the bracket in the published recurrence is zero at k=1.
    b = {1: 10}
    for k in (2, 3, 4):
        b[k] = 2 * (8 + sum(b[j] ** (k + 1 - j) for j in range(1, k)))
        assert b[k] >= 2 * b[k - 1] ** 2
    assert (b[1], b[2], b[3]) == (10, 216, 95328)

    # Locations in units of pi; pi < 22/7. The sine signs are exact.
    center, radius = Q(1, 20), Q(1, 216)
    left, right = Q(21, 432), Q(23, 432)
    pi_upper = Q(22, 7)
    assert 0 < center - radius <= left < right <= center + radius
    assert (center + radius) * pi_upper < 1
    assert b[1] * center == Q(1, 2)
    assert b[2] * left % 2 == Q(1, 2) and b[2] * right % 2 == Q(3, 2)

    # The proof uses b[k+1] >= 2*b[k]**2 for ALL k, by the last summand.
    # Thus sum_{k>=m} 1/b[k] <= 2/b[m]; this script checks the constants.
    first_bound = b[1] ** 2 * radius * pi_upper + 1 + Q(2, b[3])
    second_rest = b[1] ** 2 + 1 + Q(2, b[4])
    assert first_bound < 3
    assert second_rest < 102 and b[2] - second_rest > 114
    print("b_1,...,b_4:", *b.values())
    print("upper bound for |F'|:", first_bound, "< 3")
    print("lower bound for opposite endpoint margins:", b[2] - second_rest, "> 114")


def check_old_family():
    """Verify sufficient numerical inequalities for every b >= 200."""
    b = 200
    assert Q(2*22, 7*10) < Q(3, 4)
    assert Q(22, 7*b) < Q(1, 8)
    assert Q(22, 14) + 1 + Q(2, b) < 3
    assert 1 + Q(2, b) < Q(b, 2)


if __name__ == "__main__":
    check_first_pair()
    check_old_family()
    a = amplitude(3)
    b = amplitude(3, a)
    c = amplitude(3, b)
    g, jumps = first_grid(a, b)
    check_segments(a, b, c, g, jumps)
    compressed_layers([3] * 7)
    compressed_layers([Q(1, 100), 10**6, 1, 10**90, 2, 3])
    print("PASS: finite parameter, mesh and local error checks only.")
