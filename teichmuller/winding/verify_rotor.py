"""Exact angular and combinatorial checks for rotor.md (Python 3.11+).

This is NOT a PDE solver. It checks placement, angular margins and counting,
conditional on the analytic satellite rule. It does not certify a numerical
small-hole radius. Only the Python standard library is needed.
"""
from argparse import ArgumentParser
from bisect import bisect_left
from fractions import Fraction as Q
from itertools import product


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def check_window_bounds():
    # alpha < d+R, hence 0 < cos(beta) < 2(d+R) < 1/4.
    # sin(pi/8)>1/4 follows from strict concavity of sin on [0, pi/2].
    d, radius = Q(1, 2**10), Q(1, 2**16)
    require(0 < radius < d and 2*(d+radius) < Q(1, 4), "angle bound")
    # We only need 3/8 < beta/pi < 1/2. No evaluation of acos is needed.


def gate_reading(selector, satellite):
    """Units of pi. Includes independent angular errors <= pi/64."""
    gap = (satellite-selector) % 2
    gap = min(gap, 2-gap)
    noise = 2*Q(1, 64)
    if gap + noise < Q(3, 8):
        return 1
    require(gap-noise > Q(1, 2), ("ambiguous angular margin", gap))
    return 0


def truth_vector(positions):
    require((positions[0]-positions[1]) % 2 != 0, "coincident settings")
    return tuple(gate_reading(Q(m, 2), positions[n])
                 for m, n in product(range(2), repeat=2))


def check_gates():
    for name, start, step, expected in (
        ("AND", Q(5, 4), -Q(1, 2), (0, 0, 0, 1)),
        ("XOR", Q(3, 4), -Q(1),    (0, 1, 1, 0)),
        ("OR",  Q(3, 4), -Q(1, 2), (0, 1, 1, 1)),
    ):
        actual = truth_vector((start, start+step))
        require(actual == expected, (name, actual))
        print(name, "00,01,10,11:", actual)

    # Generate all pairs of angular positions without an expected truth table.
    offsets = (Q(-3, 4), Q(3, 4), Q(-1, 4), Q(1, 4))
    vectors = {truth_vector((x-Q(1, 16), y+Q(1, 16)))
               for x, y in product(offsets, repeat=2)}
    require(vectors == set(product(range(2), repeat=4)), "Boolean coverage")
    print("PASS: all 16 Boolean maps, with independent pi/64 angle margins.")


def make_scales(limit):
    """Angles in ticks xi=h/[8(Q+1)]; store positions before either input."""
    require(limit >= 1, "positive integer range")
    half_square = limit**2//4
    moving = limit**2 + 2*half_square
    fixed = limit**2 - 2*half_square - 1
    step = 8*(moving+1)
    beta = 8*limit*step
    negative, positive = [], []
    serial = 0
    for side, direction, maximum, target in (
        (1, 1, 2*limit, negative), (-1, 1, limit, positive),
        (1, -1, limit, positive)
    ):
        # At the right end, the positive-turn scale extends inwards.
        for j in range(1, maximum+1):
            base = side*beta + direction*(2*j-1)*(step//2)
            for _ in range(j//2):
                serial += 1
                target.append(base+serial)
    require(serial == moving and fixed >= 0, "scale sizes")
    parked = tuple(range(1, fixed+1))
    return step, beta, tuple(negative), tuple(positive), parked


def place_satellites(scales, right_input):
    """Only the right input turns the scales. No selector angle is used."""
    step, _, negative, positive, parked = scales
    turn = right_input*step
    return sorted([x-turn for x in negative]+[x+turn for x in positive]
                  +list(parked))


def distance_to_scale(positions, edge, index):
    """Exact distance from a window endpoint to the sorted tick set."""
    if index == 0:
        return positions[0]-edge
    if index == len(positions):
        return edge-positions[-1]
    return min(positions[index]-edge, edge-positions[index-1])


def check_product(limit):
    scales = make_scales(limit)
    step, beta = scales[:2]
    for n in range(limit+1):
        positions = place_satellites(scales, n)
        size = len(positions)
        require(size == 2*limit**2-1 and size % 2 == 1, "satellite parity")
        # Adjacent nominal positions differ by >= 1 tick. The total span
        # is < 3 beta, so the unused arc exceeds beta since 2 pi > 4 beta.
        require(all(y-x >= 1 for x, y in zip(positions, positions[1:])),
                ("overlap", limit, n))
        require(positions[-1]-positions[0] < 3*beta, "wrap-around clearance")
        for m in range(limit+1):
            selector = m*step
            # With beta<pi/2, these bounds exclude wrap-around even under
            # independent errors of 1/4 tick in each of the two angles.
            require(2*max(abs(positions[0]-selector),
                          abs(positions[-1]-selector)) < 3*beta,
                    ("angle branch", limit, m, n))
            left, right = selector-beta, selector+beta
            lo = bisect_left(positions, left)
            hi = bisect_left(positions, right)
            clearance = min(distance_to_scale(positions, left, lo),
                            distance_to_scale(positions, right, hi))
            require(8*clearance >= 3*step and 2*clearance > 1,
                    ("edge clearance", limit, m, n, clearance))
            active = hi-lo
            output = active-(size-1)//2
            # Multiplication is used for the expected answer, not the placement.
            require(output == m*n, ("product", limit, m, n, active, output))
            if (limit, m, n) == (3, 2, 3):
                require((size, active, output) == (17, 14, 6), "worked example")
    return (limit+1)**2


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, metavar="K",
                        help="verify all input pairs for this positive K only")
    args = parser.parse_args()
    if args.limit is not None and args.limit < 1:
        parser.error("K must be a positive integer")
    check_window_bounds()
    check_gates()
    limits = ([args.limit] if args.limit is not None
              else [*range(1, 17), 24, 32, 64])
    total = 0
    for limit in limits:
        total += check_product(limit)
    print("PASS: K =", limits)
    print(f"Checked {total} input pairs, including tick spacing and edge margins.")
    print("Angular certificate only; no PDE or numerical radius certification.")


if __name__ == "__main__":
    main()
