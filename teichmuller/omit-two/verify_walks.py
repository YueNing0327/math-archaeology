"""Exact finite checks for the closed-walk lift. Python 3.11+, no packages.

Vertices are 0..n-1. A tuple of L entries is the walk of L directed
arcs obtained by appending its first entry. Length m=n-k costs one.
At that length a column has a designated omitted k-set, not merely
an unlabelled price. The comparison concerns upper bounds on costs.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, perm


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def arcs(word):
    return zip(word, word[1:] + word[:1])


def no_close_repeats(word, m):
    """All cyclic gaps 1..max(1,L-m) must join distinct vertices."""
    L = len(word)
    return all(word[i] != word[(i + gap) % L]
               for gap in range(1, max(1, L - m) + 1) for i in range(L))


def short_pieces(word):
    """Split repeatedly at the first duplicate, preserving all arcs."""
    seen = {}
    for j, v in enumerate(word):
        if v in seen:
            i = seen[v]
            yield from short_pieces(word[i:j])
            yield from short_pieces(word[j:] + word[:i])
            return
        seen[v] = j
    yield word


def replay(word, m):
    L = len(word)
    simple = len(set(word)) == L
    if not simple:
        # Check the stronger assertion for EVERY possible first cut.
        for i, a in enumerate(word):
            for j in range(i + 1, L):
                if a == word[j]:
                    check(2 <= j-i < m and 2 <= L-j+i < m,
                          ("first cut", word, m, i, j))
        pieces = list(short_pieces(word))
        check(all(2 <= len(c) < m and len(set(c)) == len(c) for c in pieces),
              ("nonfree or nonsimple", word, m, pieces))
        check(Counter(arcs(word)) == Counter(e for c in pieces for e in arcs(c)),
              ("arc mismatch", word, m, pieces))
    return simple


def actual_columns(n):
    """Generate labelled k=2 columns directly; no use of orbit counts."""
    vertices = tuple(range(n))
    for L in range(2, n+1):
        for omitted in (combinations(vertices, 2) if L == n-2 else ((),)):
            allowed = tuple(v for v in vertices if v not in omitted)
            starts = allowed[:1] if L in (n-2, n) else allowed

            def visit(prefix):
                if len(prefix) == L:
                    if prefix[-1] == prefix[0]:
                        return
                    if L == n and (prefix[-2] == prefix[0] or prefix[-1] == prefix[1]):
                        return
                    yield prefix, omitted
                    return
                for v in allowed:
                    if v == prefix[-1]:
                        continue
                    if L == n and len(prefix) >= 2 and v == prefix[-2]:
                        continue
                    yield from visit(prefix + (v,))

            for start in starts:
                yield from visit((start,))


def canonical(word):
    i = word.index(min(word))
    return word[i:] + word[:i]


def exhaust_labelled(n):
    vertices = tuple(range(n))
    m = n-2
    original = {(w, tuple(v for v in vertices if v not in w) if L == m else ())
                for L in range(2, n+1)
                for w in permutations(vertices, L) if w[0] == min(w)}
    recovered = set()
    count = split = overpaid = 0
    for w, omitted in actual_columns(n):
        count += 1
        check(no_close_repeats(w, m), ("local test", w, m))
        if len(w) == m:
            check(len(omitted) == 2 and set(omitted).isdisjoint(w) and
                  w[0] == min(set(vertices) - set(omitted)), ("label", w, omitted))
        if replay(w, m):
            # A simple paid column must keep exactly its own omitted pair.
            recovered.add((canonical(w), omitted))
        else:
            split += 1
            overpaid += int(len(w) == m)
    check(original == recovered, ("missed or extra simple columns", n))
    print(f"n={n}, k=2: {count} labelled columns; {len(original)} simple cycles;"
          f" {split} split, {overpaid} labelled charges dropped.")
    return count, split, overpaid

@lru_cache(None)
def equality_patterns(L):
    """One pattern per vertex relabelling, first occurrence order 0,1,..."""
    def extend(prefix, s):
        if len(prefix) == L:
            if prefix[-1] != 0:
                yield prefix, s
            return
        for v in range(s + 1):
            if v != prefix[-1]:
                yield from extend(prefix + (v,), max(s, v+1))
    return tuple(extend((0,), 1))


@lru_cache(None)
def checked_patterns(L, m):
    groups = Counter()
    for word, s in equality_patterns(L):
        if no_close_repeats(word, m):
            check(replay(word, m) == (s == L), ("shape", word))
            groups[s] += 1
    return groups


def from_patterns(n, k):
    m = n-k
    columns = split = overpaid = recovered = patterns = 0
    for L in range(2, n+1):
        for s, shapes in checked_patterns(L, m).items():
            patterns += shapes
            if L == m:
                # Choose the excluded set; force the start to be the
                # smallest allowed vertex. Other names need not be used.
                copies = comb(n, k)*perm(m-1, s-1)
            elif L == n:
                copies = perm(n-1, s-1)  # start at 0
            else:
                copies = perm(n, s)  # allow every starting point
            columns += copies*shapes
            if s < L:
                split += copies*shapes
                if L == m:
                    overpaid += copies*shapes
            else:
                rotations = 1 if L in (m, n) else L
                recovered += copies*shapes//rotations
    check(recovered == sum(perm(n, L)//L for L in range(2, n+1)),
          ("simple cycle count", n, k, recovered))
    return columns, split, overpaid, patterns


def obstruction(n, k):
    """Two cycles meeting only at 1. Their concatenation saves a false fee."""
    m = n-k
    h = tuple(range(1, m+1))
    d = (0, 1, *range(m+1, n-1))
    w = (0,) + h + (1,) + d[2:]
    check(len(h) == m and len(d) == k and len(w) == n, ("length", n, k))
    check(set(h) & set(d) == {1}, ("intersection", n, k))
    graph = Counter(arcs(h)) + Counter(arcs(d))
    check(graph == Counter(arcs(w)), ("bad concatenation", n, k))
    # With gap k forbidden only inside the displayed word, not across
    # its boundary, use k < m. The obstruction at the seam is invisible.
    check(all(w[i] != w[j] for i in range(n)
              for j in range(i+1, min(i+k+1, n))), ("linear window", n, k))
    check(not no_close_repeats(w, m) and no_close_repeats(w, m+1),
          ("one-step-short window", n, k))
    # Check minimal support directly: every elementary route through 1.
    successors = {u: [] for u in range(n)}
    for u, v in graph:
        successors[u].append(v)
    found = set()
    for v in successors[1]:
        path = [1]
        while v != 1:
            check(v not in path and len(successors[v]) == 1, ("route", n, k))
            path.append(v)
            v = successors[v][0]
        found.add(canonical(tuple(path)))
    check(found == {canonical(h), canonical(d)}, ("simple cycles", n, k))
    # A strictly positive version: scale by n^2, add 1 to each off-diagonal.
    # Score +1 at 1->2 and -1 on every arc off the original support.
    # Any other simple cycle using that +1 arc has an off-support arc.
    off = n*(n-1) - len(graph)
    check(m > 2 and n*n*graph[1, 2] + 1 - off > 0, ("dense witness", n, k))


if __name__ == "__main__":
    labelled = 0
    for n in range(5, 8):
        counts = exhaust_labelled(n)
        check(counts == from_patterns(n, 2)[:3], ("orbit counts", n))
        labelled += counts[0]
    cases = columns = split = overpaid = patterns = 0
    for n in range(5, 11):
        for k in range(1, n-1):
            a, b, c, p = from_patterns(n, k)
            columns += a
            split += b
            overpaid += c
            patterns += p
            cases += 1
    for k in range(2, 11):
        for n in range(2*k + 1, 2*k + 7):
            obstruction(n, k)
    print(f"PASS: {labelled} directly labelled k=2 columns; {cases} (n,k) cases"
          f" by relabelling, n=5..10, k=1..n-2, {patterns} patterns.")
    print(f"Pattern multiplicities: {columns} columns, {split} split,"
          f" {overpaid} labelled charges dropped. 54 seam obstructions OK.")
