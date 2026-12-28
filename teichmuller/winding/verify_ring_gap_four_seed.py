"""Index-four seeds and the two-position symbol of R. Standard library; run
python -B verify_ring_gap_four_seed.py. Uses the binary lifts only in part II.
"""
from collections import Counter
from functools import cache
from itertools import product
from math import comb, isqrt


def require(condition, context):
    if not condition:
        raise ArithmeticError(context)


def rank(rows, prime):
    pivots = {}
    for row in rows:
        row = [n % prime for n in row]
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in pivots:
                scale = pow(row[j], -1, prime)
                pivots[j] = [n*scale % prime for n in row]
                break
            row = [(a-row[j]*b) % prime for a, b in zip(row, pivots[j])]
    return len(pivots)


# I. A word denotes a right-nested bracket. Use (2) of ring-slope-upper.md
# with the indicated consecutive block and the two different omissions.
def action(f, g, points):
    r = len(f)
    result = 0
    for i in range(len(g)+1):
        value = ihara(g, points[:i+1]+points[i+r+1:])
        if i:
            value -= ihara(g, points[:i]+points[i+r:])
        result += ihara(f, points[i:i+r+1])*value
    return result


@cache
def ihara(word, points):
    if len(word) == 1:
        return (points[0]-points[1])**(2+2*word[0])
    f, g = word[:1], word[1:]
    return action(f, g, points)-action(g, f, points)


def descendants(k):
    # The ideal is spanned by iterated adjoints of letters on R (Jacobi).
    # R uses index 3, so the remaining k-2 letters have exactly one Y.
    for position in range(k-2):
        row = {(0, 3): 1, (3, 0): -1, (1, 2): -3, (2, 1): 3}
        for j in range(k-2):
            letter = (int(j == position),)
            out = Counter()
            for word, n in row.items():
                out[letter+word] += n
                out[word+letter] -= n
            row = out
        yield row


def kernels():
    # After translation R_2(0,u,v) is homogeneous of degree ten.
    for u in range(11):
        point = (0, u, 1)
        require(ihara((0, 3), point) == 3*ihara((1, 2), point), ("R_2", u))
    prime = 1000003
    require(all(prime % d for d in range(2, isqrt(prime)+1)), "prime")
    print("k   free   descendants   image  (modular lower bounds mod", prime, ")")
    for k in range(1, 6):
        words = [w for w in product(range(5), repeat=k) if sum(w) == 4]
        # Exact dimension by the Lyndon basis: strictly least among rotations.
        free = sum(all(w < w[i:]+w[:i] for i in range(1, k)) for w in words)
        ideal = rank(([row.get(w, 0) for w in words] for row in descendants(k)), prime)
        points = [tuple(t**j for j in range(k+1)) for t in range(2, 2+free)]
        image = rank(([ihara(w, p) for w in words] for p in points), prime)
        ihara.cache_clear()
        # The ideal maps to zero over Q, so BOTH modular lower bounds are
        # sharp if their sum is the dimension of the source.
        require(ideal+image == free, ("rank", k, free, ideal, image))
        print(f"{k:1} {free:6} {ideal:13} {image:7}")


# II. Rebuild the depth-four bracket coefficientwise from the two binary
# factors. A monomial is the tuple of lengths of the runs of zeroes.
def layer(table, weight, depth):
    return {tuple(map(len, format(mask, f"0{weight}b").split("1"))): value
            for mask, value in enumerate(table) if mask.bit_count() == depth}


def add_action(out, f, g, scalar):
    # Insert the first monomial into the second at slot i. The shared
    # exponent adds at the first end (+), or the last end (-, i>0).
    for left, a in f.items():
        for right, b in g.items():
            for i, shared in enumerate(right):
                term = list(right[:i]+left+right[i+1:])
                term[i] += shared
                out[tuple(term)] += scalar*a*b
                if i:
                    term[i] -= shared
                    term[i+len(left)-1] += shared
                    out[tuple(term)] -= scalar*a*b


def symbol():
    from verify_ring_edge_depth_finite import delta, lifted
    binary = layer(delta(), 12, 4)
    require(len(binary) == comb(12, 4), "incomplete depth-four table")
    bracket = Counter()
    for u, v, coefficient in ((3, 9, 1), (5, 7, -3)):
        a, b = lifted(u), lifted(v)
        # Each pair of depth-one normalizations has product 288.
        require(a[1]*b[1] == 288, ("scale", u, v))
        for r in range(1, 4):
            f, g = layer(a, u, r), layer(b, v, 4-r)
            add_action(bracket, f, g, coefficient)
            add_action(bracket, g, f, -coefficient)
    for powers, value in binary.items():
        require(bracket[powers] == -value, ("288 R_4 vs delta", powers))
        require(binary[powers[1:]+powers[:1]] == value, ("rotation", powers))
        require(binary[powers[::-1]] == -value, ("reflection", powers))
        if powers.count(0) == 4:
            require(value == 0, ("single position", powers))

    # All starts and all gaps. The exponent of T0 counts zeros after x;
    # T1 counts the other 3-gap zeros. Test every x^(8-j) y^j coefficient.
    for start in range(5):
        for gap in range(4):
            for j in range(9):
                powers = [0]*5
                powers[start] = 8-j
                powers[(start+gap+1) % 5] = j
                factor = (-1)**gap*comb(3, gap)
                i = j//2
                expected = 1382*factor*(-1)**i*comb(3, i) if j % 2 else 0
                require(bracket[tuple(powers)] == expected, ("symbol", start, gap, j))
    print("PASS: all 495 coefficients of 288 R_4 = -delta_4; rotations, reversal, singles.")
    print("S_1 R_4 = (691/144) xy (x^2-y^2)^3 (T1-T0)^3")


if __name__ == "__main__":
    kernels()
    symbol()
