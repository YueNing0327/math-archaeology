"""Support parity check for parity.md; run with Python 3.11+, no packages.

An explicit free decomposition of twice the base graph proves M=0 for all
tested graphs. Integer feasibility is then tested by exhaustive subtraction.
The independent mod-2 calculation uses all free cycles of the actual support,
not just the ones used to create the test input or a structural theorem.
"""
from functools import lru_cache
from itertools import chain, combinations_with_replacement, permutations


def check(condition, data):
    if not condition:
        raise ArithmeticError(data)


def examples(n):
    if n == 4:
        pairs = [(1, 4), (2, 4), (3, 4)]
        yield [(1, 2, 3)] + pairs, pairs + [(1, 2, 3, 4), (2, 3, 1, 4), (3, 1, 2, 4)]
        return
    x, y = n-1, n
    chain = tuple(range(1, x))
    for w in chain[1:-1]:
        rest = tuple(i for i in chain if i != w)
        base = [(x, *chain), (y, *rest), (x, y)]
        doubled = [(x, y, *chain), (y, x, *chain), (x, *rest), (y, *rest), (x, y)]
        yield base, doubled


def exhaust(n, extras):
    vertices = tuple(range(1, n+1))
    arc = {e: j for j, e in enumerate(permutations(vertices, 2))}

    def indices(c):
        check(len(c) == len(set(c)) >= 2, ("simple cycle", c))
        return [arc[e] for e in zip(c, c[1:] + c[:1])]

    def code(c):
        return sum(1 << (4*i) for i in indices(c))

    # Each 4-bit digit counts one arc. For the cycle space calculation the
    # same arcs are indexed densely, using one bit per edge instead.
    cycles, bits = [], []
    incident = [0] * len(arc)
    for d in range(2, n+1):
        if d == n-1:
            continue
        for c in permutations(vertices, d):
            if c[0] == min(c):
                idx = indices(c)
                for i in idx:
                    incident[i] |= 1 << len(cycles)
                cycles.append(code(c))
                bits.append(sum(1 << j for j in idx))

    def positions(mask):
        while mask:
            least = mask & -mask
            yield least.bit_length() - 1
            mask -= least

    universe = (1 << len(arc)) - 1

    @lru_cache(maxsize=40000)
    def allowed(support):
        result = (1 << len(cycles)) - 1
        for absent in positions(universe ^ support):
            result &= ~incident[absent]
        return result

    def reduce_mod2(whole, support, additional=()):
        pivots = {}
        for vector in chain((bits[c] for c in positions(allowed(support))), additional):
            while vector:
                i = vector.bit_length()
                if i not in pivots:
                    pivots[i] = vector
                    break
                vector ^= pivots[i]
        while whole:
            i = whole.bit_length()
            if i not in pivots:
                return False
            whole ^= pivots[i]
        return True

    @lru_cache(maxsize=120000)
    def clears(q, support):
        if not support:
            return not q
        possible = allowed(support)
        choices = possible
        for edge in positions(support):
            here = possible & incident[edge]
            if not here:
                return False
            if here.bit_count() < choices.bit_count():
                choices = here
        for j in positions(choices):
            remaining = q - cycles[j]
            kept = support
            for edge in positions(bits[j]):
                if not (remaining >> (4*edge)) & 15:
                    kept ^= 1 << edge
            if clears(remaining, kept):
                return True
        return False

    def positive_score(q):
        # Any successful integral clearing is also a fractional one;
        # evaluate the single/double lower bounds only on failed cases.
        table = {e: (q >> (4*i)) & 15 for e, i in arc.items()}
        for order in permutations(vertices):
            v, k = order[:-1], order[-1]
            value = table[v[-1], v[0]]
            value -= sum(table[a, b] for i, a in enumerate(v) for b in v[i+2:])
            value -= sum(table[k, b] for b in v[1:])
            if max(value, value + table[v[-2], k] - table[k, v[-1]]) > 0:
                return True
        return False

    def clears_with_extra(q, support, extra):
        if clears(q, support):
            return True
        for j, (cycle, mask) in enumerate(extra):
            if mask & ~support:
                continue
            rest, kept = q - cycle, support
            for i in positions(mask):
                if not (rest >> (4*i)) & 15:
                    kept ^= 1 << i
            if clears_with_extra(rest, kept, extra[j:]):
                return True
        return False

    check(3 + extras < 16, "arc count overflow")
    charged = [(code(c), sum(1 << i for i in indices(c)), sum(vertices)-sum(c))
               for c in permutations(vertices, n-1) if min(c) == c[0]]
    seen, blocked, restricted = set(), 0, 0
    for base, doubled in examples(n):
        initial = sum(map(code, base))
        check(all(len(c) != n-1 for c in doubled), doubled)
        check(initial*2 == sum(map(code, doubled)), ("2q", n, base))
        initial_mask = initial_parity = 0
        for c in base:
            mask = sum(1 << j for j in indices(c))
            initial_mask |= mask
            initial_parity ^= mask
        for size in range(extras+1):
            for extra in combinations_with_replacement(range(len(cycles)), size):
                q, support, parity = initial, initial_mask, initial_parity
                for j in extra:
                    q += cycles[j]
                    support |= bits[j]
                    parity ^= bits[j]
                if q in seen:
                    continue
                seen.add(q)
                feasible = clears(q, support)
                check(feasible == reduce_mod2(parity, support), (n, base, extra))
                blocked += int(not feasible)
                if not feasible:
                    # An odd marker on q must also evaluate oddly on ALL
                    # supported charged cycles. Adjoin q XOR c to its kernel.
                    differences = (parity ^ mask for _, mask, _ in charged
                                   if not (mask & ~support))
                    check(not reduce_mod2(parity, support, differences),
                          ("no simultaneous odd marker", n, q))
                    # Test the omission rule separately. Particular cyclic
                    # orientations with that omission need not all work.
                    possible, attained = set(), set()
                    rejected = []
                    for cycle, mask, omitted in charged:
                        if mask & ~support:
                            continue
                        possible.add(omitted)
                        rest, kept = q - cycle, support
                        for i in positions(mask):
                            if not (rest >> (4*i)) & 15:
                                kept ^= 1 << i
                        if clears(rest, kept):
                            attained.add(omitted)
                        else:
                            check(positive_score(rest), ("orientation score", n, rest))
                            rejected.append((cycle, mask))
                    check(possible and possible == attained, ("omissions", n, q))
                    if rejected:
                        # Even unlimited copies of all individually rejected
                        # orientations together must fail to clear the graph.
                        check(not clears_with_extra(q, support, rejected),
                              ("joint orientations", n, q))
                        restricted += 1
    print(f"n={n}, at most {extras} extra free cycles: {len(seen)} tables;"
          f" free={len(seen)-blocked}, mod-2 obstruction={blocked},"
          f" orientation-restricted holes={restricted}.")


if __name__ == "__main__":
    for n, count in [(4, 4), (5, 3), (6, 2), (7, 1)]:
        exhaust(n, count)
