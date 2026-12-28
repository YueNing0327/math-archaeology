"""Finite checks for memory.md on a simple-root chamber of binary forms.

    python -B kempe/curve-rank/memory.py
    python -B kempe/curve-rank/memory.py 4 5

The arguments count 2r real roots and s upper-half-plane roots, d = r+s.
Bits refer to the size of a state label, not the precision of real coefficients.
The checks exercise the discrete parts of the proof; they do not replace the
covering-space or continuous interpolation arguments.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, factorial

if __package__:
    from .returns import enumerate_orbits, minimum_states
else:
    from returns import enumerate_orbits, minimum_states


def hard(r, s):
    return r > 0 and r % 2 == 0 and s > r and s % 2 == 1


def costs(r, s):
    """Return rank 2, rank 3, rank 4, and rank 3 with trivial real rotation."""
    if min(r, s) < 0 or r+s < 1:
        raise ValueError("Require r,s >= 0 and r+s >= 1.")
    two = minimum_states(r, s)[0] if r else 1
    if not hard(r, s):
        return two, 1, 1, 1
    q = r & -r
    b = (s-r+1)//2
    return two, q, 1, comb(s, b)


def arc_class(r, page):
    """Selected positive arcs after page real rotations (indices start at 0)."""
    if r < 1:
        raise ValueError("Need at least one positive arc.")
    q = r & -r
    return range(page % q, r, q)


def display(r, s):
    two, three, four, blind = costs(r, s)
    print(f"degree={2*(r+s)}, real roots={2*r}, conjugate pairs={s}")
    print("rank budget      states     bits")
    for label, number in zip(("2", "3", "4", "3 (h=1)"), (two, three, four, blind)):
        print(f"{label:<11} {number:>11} {(number-1).bit_length():>8}")
    if hard(r, s):
        print(f"q={three}; positive arcs on page k: index = k mod q (zero-based).")
        if r <= 32:
            pages = [list(arc_class(r, k)) for k in range(three+1)]
            print("Real rotation:", " -> ".join(map(str, pages)))
        print(f"If real rotation must fix the state, mark {(s-r+1)//2} of {s} pairs.")
    print("These count states across all loops, not the period of one given loop.")


def check_arcs():
    """Enumerate all odd subsets, without using a period formula to group them."""
    total = 0
    for r in range(1, 19):
        mask = (1 << r)-1
        seen = bytearray(mask+1)
        periods = set()
        for start in range(1, mask+1):
            if seen[start] or start.bit_count() % 2 == 0:
                continue
            x, length = start, 0
            while not seen[x]:
                seen[x] = 1
                length += 1
                x = ((x << 1) & mask) | (x >> (r-1))
            assert x == start
            periods.add(length)
        q = r & -r
        assert min(periods) == q and all(h % q == 0 for h in periods)
        assert sum(seen) == 1 << (r-1)
        total += sum(seen)
    for r in range(1, 257):
        start = set(arc_class(r, 0))
        x = start
        assert len(x) % 2 == 1
        for length in range(1, r+1):
            x = {(i+1) % r for i in x}
            assert x == set(arc_class(r, length))
            if x == start:
                break
        assert length == (r & -r)
    print(f"Odd subsets: {total} (r=1..18); explicit arc classes through r=256.")


def symmetric_subgroups(s):
    """All subgroups of S_s, growing each subgroup one generator at a time."""
    items = list(permutations(range(s)))
    index = {p: i for i, p in enumerate(items)}
    mul = [[index[tuple(a[j] for j in b)] for b in items] for a in items]
    assert items[0] == tuple(range(s))
    small = frozenset([0])
    pending = [(small, ())]
    known = {small}
    while pending:
        group, generators = pending.pop()
        yield [items[i] for i in group]
        outside = set(range(len(items))).difference(group)
        while outside:
            g = outside.pop()
            # All elements in the same coset produce the same extension.
            outside.difference_update(mul[g][h] for h in group)
            extended = generators+(g,)
            reached = set(group)
            stack = list(group)
            while stack:
                now = stack.pop()
                for op in extended:
                    nxt = mul[now][op]
                    if nxt not in reached:
                        reached.add(nxt)
                        stack.append(nxt)
            new = frozenset(reached)
            if new not in known:
                pending.append((new, extended))
                known.add(new)


def derived_orbit_sizes(group):
    """[a,b] sends ba(i) to ab(i); components give the commutator orbits."""
    s = len(group[0])
    components = list(range(s))
    for a, b in combinations(group, 2):
        for i in range(s):
            u, v = components[b[a[i]]], components[a[b[i]]]
            if u != v:
                components = [u if c == v else c for c in components]
    return sorted(Counter(components).values())


def possible_marks(blocks):
    """Every invariant mark is a union of orbits. Complement once if needed."""
    sums = {0}
    for k in blocks:
        sums |= {i+k for i in sums}
    return sorted(j for j in sums if 0 < 2*j <= sum(blocks))


def check_subgroups():
    for s, expected in ((3, 6), (5, 156)):
        least = [factorial(s)]*(1+s//2)
        count, exceptions = 0, []
        for group in symmetric_subgroups(s):
            count += 1
            index = factorial(s)//len(group)
            blocks = derived_orbit_sizes(group)
            for j in possible_marks(blocks):
                least[j] = min(least[j], index)
                if index < comb(s, j):
                    exceptions.append((j, index, blocks))
                if index == comb(s, j):
                    # Equality requires the group itself to preserve a j-set.
                    assert any(all({g[i] for i in mark} == set(mark) for g in group)
                               for mark in combinations(range(s), j))
        assert count == expected
        if s == 3:
            assert exceptions == [(1, 2, [1, 1, 1])]
        else:
            assert not exceptions
            assert least[1:] == [comb(s, j) for j in range(1, 1+s//2)]
        print(f"S_{s}: all {count} subgroups; minimum indices by mark size {least[1:]}.")


def check_three_strands():
    """The exceptional A3 mark cannot stay put on the two-sheet even braid cover.

    Here h=1. U and V act by translations on the axis of the real rotation.
    U^3=V^3 forces the translations to coincide, so U V^{-1} fixes an edge.
    Its permutation must fix the marks on the side of a specified real root.
    """
    u, v = "12", "21"
    word = u*3
    braid_relation = {"121": "212", "212": "121"}
    assert braid_relation[word[:3]] + braid_relation[word[3:]] == v*3
    for word in (u, v):
        assert len(word) % 2 == 0
    permutation = [0, 1, 2]
    for letter in u+v[::-1]:  # inverse transpositions equal themselves
        i = int(letter)-1
        permutation[i], permutation[i+1] = permutation[i+1], permutation[i]
    for size in (1, 2):
        for mark in combinations(range(3), size):
            assert {permutation[i] for i in mark} != set(mark)
    print("B_3: U^3=V^3, U V^(-1) moves every admissible mark.")


def partitions(n, lower=1):
    if n == 0:
        yield ()
    for k in range(lower, n+1):
        for tail in partitions(n-k, k):
            yield (k,)+tail


@lru_cache(maxsize=None)
def abelian_bound(n):
    # A transitive abelian permutation group on k letters is regular.
    # Maximize the product of its orbit sizes without fixing their number.
    if n == 0:
        return 1
    return max(k*abelian_bound(n-k) for k in range(1, n+1))


def check_block_bounds():
    """No list of all subgroups is required once orbit sizes are known.

    P permutes equally sized [P,P]-orbits through an abelian group.
    Its action within blocks has order at most the product of their factorials.
    This check uses the separate multiplicities, not a uniform asymptotic bound.
    """
    cases = ties = 0
    for s in range(5, 32, 2):
        for blocks in partitions(s):
            order_bound = 1
            for size, count in Counter(blocks).items():
                order_bound *= factorial(size)**count * abelian_bound(count)
            for j in possible_marks(blocks):
                upper = order_bound*comb(s, j)
                assert upper <= factorial(s), (s, blocks, j)
                if upper == factorial(s):
                    assert blocks == (j, s-j) or (j == 2 and blocks == (1, 1, s-2))
                    ties += 1
                cases += 1
    print(f"Orbit partition / mark checks: {cases} (odd s=5..31), {ties} ties.")


def verify():
    if not __debug__:
        raise RuntimeError("Run without -O.")
    check_arcs()
    check_subgroups()
    check_three_strands()
    check_block_bounds()
    assert costs(0, 5) == (1, 1, 1, 1)
    assert costs(1, 10) == (252, 1, 1, 1)
    assert costs(2, 3) == (6, 2, 1, 3)
    assert costs(4, 5) == (20, 4, 1, 5)
    assert costs(6, 7) == (42, 2, 1, 7)
    for d in range(1, 9):
        for r in range(1, d+1):
            two, three, four, blind = costs(r, d-r)
            assert enumerate_orbits(r, d-r)[0] == two
            assert four <= three <= blind <= two
    print("PASS: rank-2 orbit comparison through degree 16 and state tables.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("counts", nargs="*", type=int, metavar="COUNT",
                        help="r s (half the real-root count and conjugate-pair count)")
    counts = parser.parse_args().counts
    if not counts:
        verify()
    elif len(counts) == 2 and min(counts) >= 0 and sum(counts):
        display(*counts)
    else:
        parser.error("Expected r s, both nonnegative and not both zero.")
