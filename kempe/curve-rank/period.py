"""Exact single-loop periods and the two orders of play. See period.md.

Python 3.11+, no dependencies. The general chamber search enumerates integer
partitions of s; use --degree instead to avoid it for large total degrees.
"""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations
from math import comb, gcd, isqrt, lcm


def partitions(n, minimum=1):
    if n == 0:
        yield ()
        return
    for k in range(minimum, n//2+1):
        for rest in partitions(n-k, k):
            yield (k,)+rest
    if n >= minimum:
        yield (n,)


def legal(r, s):
    """A first factor takes i real roots and j conjugate pairs."""
    for j in range(s+1):
        i = r+s-2*j
        if 0 <= i <= 2*r:
            yield i, j


def fixed_loop(r, turn, cycles):
    """Return (period, i, j, complement_swap). turn is in units of TWO roots."""
    s = sum(cycles)
    real_order = r // gcd(r, turn)
    if real_order % 2 == 0 and all(x % 2 == 0 for x in cycles):
        return 1, r, s//2, True
    choices = [(r // gcd(r, turn*i), i, j) for i, j in legal(r, s)]
    order = lcm(real_order, *cycles)
    # A shortest oriented period divides the order. The upper bound from
    # section 2 of period.md avoids walking up to that possibly huge order.
    upper = elementary_bound(r, s)
    for k in range(1, upper+1):
        if order % k:
            continue
        possible = 1
        for length in cycles:
            count = gcd(length, k)
            step = length//count
            for _ in range(count):
                possible |= possible << step
        for real_period, i, j in choices:
            if k % real_period == 0 and ((possible >> j) & 1):
                return k, i, j, False
    raise AssertionError((r, turn, cycles, upper))


def elementary_bound(r, s):
    if s == 0:
        return 1
    if s % 2 == 0:
        return max(2, s-1)
    if s <= r:
        return r // gcd(r, s)
    return (r & -r) * s


def worst_announced(r, s):
    """P(r,s): announce a loop first; choose its best starting Gram second."""
    best = (0, 0, ())
    q = r & -r
    for cycles in partitions(s):
        # Odd cycles preclude swapping. Otherwise only the real rotations
        # of odd order can be interesting; taking a turn q dominates those.
        turn = 1 if any(x % 2 for x in cycles) else q
        k = fixed_loop(r, turn, cycles)[0]
        if k > best[0]:
            best = k, turn % r, cycles
        if k == elementary_bound(r, s):
            break
    return best


@lru_cache(None)
def cycle_orders(s):
    """For a given lcm retain only the fewest nontrivial cycles realizing it."""
    least = {}
    for cycles in partitions(s):
        order = lcm(*cycles)
        cost = len(cycles)-cycles.count(1)
        least[order] = min(cost, least.get(order, s+1))
    return tuple(least.items())


def worst_precommitted(r, s):
    """C(r,s): choose a starting Gram before the adversary announces a loop."""
    orders = cycle_orders(s)
    return min((max(lcm(r//gcd(r, i), z) for z, cost in orders
                    if cost <= min(j, s-j)), i, j) for i, j in legal(r, s))


def all_states(r, s):
    return min(r//gcd(r, i) * comb(s, j) for i, j in legal(r, s))


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))


def degree_max(d):
    """Max of P over chambers with 2r real roots, 2d total degree."""
    if d == 1:
        return 1, 1, ()
    if d == 3:
        return 2, 1, (2,)
    if d % 2 == 0:
        return d-1, 1, (d-1,)
    q = 1 << (d.bit_length()-2)
    for r in (q, q//2):
        for p in range(d-r, d//2, -2):
            if prime(p):
                return r*p, r, (p,)+(1,)*(d-r-p)
    raise AssertionError("Missing prime")


def direct_check(r, s):
    """Independent state enumeration: act on actual subsets, not periods."""
    n = 2*r
    candidates = []
    for j in range(s+1):
        i = r+s-2*j
        if not 0 <= i <= n:
            continue
        real_masks = [sum(1 << b for b in x) for x in combinations(range(n), i)]
        pair_masks = [sum(1 << b for b in x) for x in combinations(range(s), j)]
        candidates.append((j, real_masks, pair_masks))
    worst = {(a, j): 0 for j, real_masks, _ in candidates for a in real_masks}
    full = (1 << (n+s))-1
    largest = 0
    move_count = 0
    state_count = 0
    for cycles in partitions(s):
        perm = []
        for x in cycles:
            start = len(perm)
            perm.extend(range(start+1, start+x))
            perm.append(start)
        act = [sum(((x >> a) & 1) << b for a, b in enumerate(perm))
               for x in range(1 << s)]
        for turn in range(r):
            move_count += 1
            shift = 2*turn
            low = (1 << n)-1
            rotate = [((a << shift) & low) | (a >> (n-shift)) for a in range(1 << n)]
            minimum = None
            for j, real_masks, pair_masks in candidates:
                for a in real_masks:
                    longest = 0
                    for b in pair_masks:
                        state_count += 1
                        x, y = a, b
                        start = a | (b << n)
                        steps = 0
                        while True:
                            x, y = rotate[x], act[y]
                            steps += 1
                            if (x | (y << n)) in (start, full ^ start):
                                break
                        longest = max(longest, steps)
                        minimum = min(minimum, steps) if minimum is not None else steps
                    # Varying b over all subsets is equivalent to conjugating
                    # the permutation while keeping the initial b fixed.
                    worst[a, j] = max(worst[a, j], longest)
            assert minimum == fixed_loop(r, turn, cycles)[0], (r, turn, cycles)
            largest = max(largest, minimum)
    assert largest == worst_announced(r, s)[0]
    assert min(worst.values()) == worst_precommitted(r, s)[0]
    return move_count, state_count


def verify():
    if not __debug__:
        raise RuntimeError("Run without -O")
    moves = states = 0
    for d in range(1, 9):
        for r in range(1, d+1):
            a, b = direct_check(r, d-r)
            moves += a
            states += b
    print(f"PASS: 36 chambers, {moves} rotation/cycle types, {states} labeled starts.")
    for d in range(1, 27):
        largest = 0
        for r in range(1, d+1):
            s = d-r
            p, turn, cycles = worst_announced(r, s)
            assert fixed_loop(r, turn, cycles)[0] == p
            c = worst_precommitted(r, s)[0]
            assert p <= c <= all_states(r, s)
            if s % 2 and s <= r:
                assert p == r//gcd(r, s)
            if s % 2 and s > r and prime(s):
                assert p == (r & -r)*s
            if r == 1:
                assert c == max(z for z, _ in cycle_orders(s))
                assert p == (1 if s == 0 else s if s % 2 else max(2, s-1))
            largest = max(largest, p)
        assert largest == degree_max(d)[0], (d, largest)
    print("PASS: both orders of play and chamber bounds through total degree 52.")
    for d in range(5, 51, 2):
        q = 1 << (d.bit_length()-2)
        assert (degree_max(d)[1] != q) == (d == 17)
    for d in range(1, 513):
        score, r, cycles = degree_max(d)
        assert r+sum(cycles) == d
        assert fixed_loop(r, 1, cycles)[0] == score
    print("PASS: extremal witnesses through total degree 1024.")
    assert (worst_announced(1, 10)[0], worst_precommitted(1, 10)[0],
            all_states(1, 10)) == (9, 30, 252)
    print("r=1, s=10: announced 9, precommitted 30, all loops 252.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("counts", type=int, nargs="*", help="r s, where there are 2r real roots")
    parser.add_argument("--degree", type=int, help="half-degree d = r+s")
    parser.add_argument("--turn", type=int, default=1, help="turn by twice this many real roots")
    parser.add_argument("--cycles", type=int, nargs="*", help="upper-half-plane cycle lengths, sum s")
    args = parser.parse_args()
    if args.degree is not None:
        if args.counts or args.cycles is not None or args.degree < 1:
            parser.error("--degree takes a positive half-degree only.")
        d = args.degree
        p, r, cycles = degree_max(d)
        print(f"Degree {2*d}: maximum {p}; r={r}, s={d-r}, turn=1, cycles={cycles}.")
    elif args.counts:
        if len(args.counts) != 2 or args.counts[0] < 1 or args.counts[1] < 0:
            parser.error("Use r >= 1 and s >= 0.")
        r, s = args.counts
        if args.cycles is not None:
            if min(args.cycles, default=1) < 1 or sum(args.cycles) != s:
                parser.error("Cycle lengths must be positive and sum to s.")
            k, i, j, flip = fixed_loop(r, args.turn, args.cycles)
            print(f"Best period {k}; one factor: {i} real roots, {j} pairs. Swap: {flip}.")
        else:
            p, turn, cycles = worst_announced(r, s)
            print(f"Announced: {p}; witness: turn={turn}, cycles={cycles}.")
            print(f"Precommitted: {worst_precommitted(r, s)[0]}; all loops: {all_states(r, s)}.")
    elif args.cycles is None:
        verify()
    else:
        parser.error("--cycles requires r and s.")


if __name__ == "__main__":
    main()
