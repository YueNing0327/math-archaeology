"""Exact four- and five-flat censuses for all-real octics, plus a degree-12 example.

Run from the repository root: python -B kempe/curve-rank/census4.py
Uses no primes and no floating point. The search projects integer rows modulo
successive pivots, retaining each projected primitive direction and a bit mask
for the original points that it represents. See max_flats for completeness.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import gcd

if __package__:
    from .plane import all_partitions, combine, difference, pairings, product, reduce_vector
else:
    from plane import all_partitions, combine, difference, pairings, product, reduce_vector


def full_closure(points, indices):
    """Independent check on uncompressed, doubled symmetric matrices."""
    base = points[indices[0]]
    basis = []
    for i in indices[1:]:
        row = reduce_vector(difference(points[i], base), basis)
        divisor = gcd(*row)
        if divisor:
            j = next(j for j, value in enumerate(row) if value)
            basis.append((j, tuple(value // divisor for value in row)))
    closure = tuple(i for i, p in enumerate(points)
                    if not any(reduce_vector(difference(p, base), basis)))
    return len(basis), closure


def project(rows, start):
    """Quotient by one pivot. Merge equal directions, in first-occurrence order."""
    pivot = rows[start][0]
    i = next(i for i, x in enumerate(pivot) if x)
    a = pivot[i]
    other = pivot[:i] + pivot[i+1:]
    groups = {}
    for row, mask in rows[start+1:]:
        b = row[i]
        rest = row[:i] + row[i+1:]
        if b:
            image = tuple(a * u - b * v for u, v in zip(rest, other))
            divisor = gcd(*image)
            # The input representatives are pairwise non-proportional.
            assert divisor
            if next(x for x in image if x) < 0:
                divisor = -divisor
            rest = tuple(x // divisor for x in image)
        # With b=0 the old primitive representative remains primitive.
        groups[rest] = groups.get(rest, 0) | mask
    return list(groups.items())


def qmul(x, y):
    """Arithmetic in Z[sqrt(2)], (a,b) denotes a + b*sqrt(2)."""
    a, b = x
    c, d = y
    return a*c + 2*b*d, a*d + b*c


def qadd(x, y):
    return x[0] + y[0], x[1] + y[1]


def qproject(rows, start):
    """As in project, but over Q(sqrt(2))."""
    pivot = rows[start][0]
    i = next(i for i, x in enumerate(pivot) if any(x))
    a = pivot[i]
    other = pivot[:i] + pivot[i+1:]
    groups = {}
    for row, mask in rows[start+1:]:
        b = row[i]
        rest = row[:i] + row[i+1:]
        if any(b):
            image = [difference(qmul(a, u), qmul(b, v)) for u, v in zip(rest, other)]
            # Multiply by the conjugate of the first nonzero entry. Proportional
            # rows now differ by a rational scalar; primitive normalization works.
            c, d = next(x for x in image if any(x))
            image = [qmul((c, -d), x) for x in image]
            divisor = gcd(*(value for entry in image for value in entry))
            if c*c < 2*d*d:
                divisor = -divisor
            rest = tuple((u // divisor, v // divisor) for u, v in image)
        groups[rest] = groups.get(rest, 0) | mask
    return list(groups.items())


def qclosure(points, indices):
    """Recheck via rational rank on each row and its sqrt(2) multiple."""
    rows = []
    for p in points:
        row = ((1, 0),) + tuple(p)
        rows.append(tuple(x for entry in row for x in entry))
        rows.append(tuple(x for entry in row for x in qmul((0, 1), entry)))
    # Add the zero vector as base point, converting affine to linear rank.
    rows.append((0,) * len(rows[0]))
    rank, closure = full_closure(rows, (len(rows)-1,) + tuple(
        2*i + j for i in indices for j in (0, 1)))
    assert rank % 2 == 0 and all((2*i in closure) == (2*i+1 in closure)
                                for i in range(len(points)))
    return rank // 2 - 1, tuple(i for i in range(len(points)) if 2*i in closure)


def max_flats(points, dimension, *, quadratic=False):
    """Find all maximum subsets spanning a flat of the requested dimension.

    For common readout, only six entries are free: omit the diagonal and
    nearest off-diagonal; each anti-diagonal sum recovers its one missing
    entry or symmetric pair. Add a leading 1 to turn affine rank into rank.

    Recurse for dimension+1 independent rows. At each step, choose a projective
    class, add ALL of its indices, then quotient the remaining later classes
    by its representative. Earlier skipped classes can be forgotten: for any
    actual flat, following its lexicographically first independent rows never
    skips a class within the flat. Indeed, a class modulo an included span is
    either wholly in the flat or wholly outside. Every retained candidate is
    a subset of a genuine flat; even if a branch omits some other points
    in its closure, the greedy branch for that closure recovers them all.
    Thus every maximum is found, with no assumption of general position.
    """
    assert dimension in (4, 5) and all(len(p) == 25 for p in points)
    coordinates = (2, 3, 4, 8, 9, 14)
    one, quotient, closure = ((1, 0), qproject, qclosure) if quadratic else (1, project, full_closure)
    rows = [((one,) + tuple(p[j] for j in coordinates), 1 << i)
            for i, p in enumerate(points)]
    assert len({row for row, _ in rows}) == len(rows)
    best, winners = dimension + 1, set()
    if dimension == 5 and len(points) == 35:
        # Certify a lower bound on the actual data before using it to prune.
        sample = tuple(range(15))
        if closure(points, sample) == (5, sample):
            best = 15

    def search(active, chosen, left):
        nonlocal best
        if len(active) < left:
            return
        size = chosen.bit_count()
        available = size + sum(mask.bit_count() for _, mask in active)
        for i, (_, mask) in enumerate(active):
            if available < best or len(active) - i < left:
                break
            available -= mask.bit_count()
            if left == 1:
                count = size + mask.bit_count()
                if count > best:
                    best = count
                    winners.clear()
                if count == best:
                    winners.add(chosen | mask)
            else:
                search(quotient(active, i), chosen | mask, left - 1)

    search(rows, 0, dimension + 1)
    results = sorted(tuple(i for i in range(len(points)) if mask >> i & 1)
                     for mask in winners)
    assert results and all(len(ids) == best for ids in results)
    for ids in results:
        assert closure(points, ids) == (dimension, ids)
    return results


def max_four_flats(points):
    return max_flats(points, 4)


def regular_octagon():
    """All 35 partitions at 0, infinity, +/-1, +/-(1+sqrt(2)), +/-(1-sqrt(2))."""
    # Each factor is AX + (b+c*sqrt(2))Y, given by A and (b,c).
    roots = ((1, (0, 0)), (0, (1, 0)), (1, (-1, 0)), (1, (1, 0)),
             (1, (1, 1)), (1, (-1, -1)), (1, (1, -1)), (1, (-1, 1)))

    def bundle(indices):
        coefficients = [(1, 0)]
        for i in sorted(indices):
            a, b = roots[i]
            new = [(0, 0)] * (len(coefficients) + 1)
            for j, value in enumerate(coefficients):
                new[j] = qadd(new[j], qmul((a, 0), value))
                new[j+1] = qadd(new[j+1], qmul(b, value))
            coefficients = new
        return coefficients

    target = [0, 1, 0, -7, 0, 7, 0, -1, 0]
    points = []
    for tail in combinations(range(1, 8), 3):
        first = {0, *tail}
        a, b = bundle(first), bundle(set(range(8)) - first)
        h = [qadd(qmul(x, v), qmul(y, u)) for x, y in zip(a, b) for u, v in zip(a, b)]
        readout = [(0, 0)] * 9
        for index, entry in enumerate(h):
            j = sum(divmod(index, 5))
            readout[j] = qadd(readout[j], entry)
        assert readout == [(2*t, 0) for t in target]
        points.append(h)

    witnesses = []
    for sign in (1, -1):
        def value(h):
            return qadd(qmul((1, 2*sign), qadd(h[2], h[14])),
                        qadd(h[8], qmul((0, 4*sign), h[4])))
        values = list(map(value, points))
        expected = Counter({(0, 0): 17})
        for (x, y), count in (((0, 8), 4), ((8, 8), 3), ((24, -8), 2)):
            for k in (1, -1):
                expected[k*x, k*y*sign] = count
        assert Counter(values) == expected
        selected = tuple(i for i, x in enumerate(values) if x == (0, 0))
        assert qclosure(points, selected) == (5, selected)
        witnesses.append(selected)
    assert witnesses[0] != witnesses[1]
    assert max_flats(points, 5, quadratic=True) == sorted(witnesses)
    print("Regular octagon: exactly two 17-point hyperplanes over Q(sqrt(2)).")
    print("  1+2*sqrt(2):", witnesses[0], "; 1-2*sqrt(2):", witnesses[1])


def same_pair_cuts():
    groups = [{0, *s} for s in combinations(range(1, 8), 3)]
    cuts = {(a, b): tuple(i for i, g in enumerate(groups) if (a in g) == (b in g))
            for a, b in combinations(range(8), 2)}
    assert len(set(cuts.values())) == 28 and all(len(ids) == 15 for ids in cuts.values())
    return cuts


def matchings(indices):
    if not indices:
        yield ()
        return
    for j in indices[1:]:
        for other in matchings(tuple(k for k in indices[1:] if k != j)):
            yield ((indices[0], j),) + other


def structural_families(roots, dimension=4):
    """Independent combinatorial descriptions of the maximizers in our samples."""
    pairs = tuple(combinations(range(8), 2))
    groups = [{0, *s} for s in combinations(range(1, 8), 3)]
    seven = set()
    for (a, b), (c, d) in combinations(pairs, 2):
        if len({a, b, c, d}) == 4:
            # Each of two disjoint root pairs must be monochromatic.
            ids = tuple(i for i, g in enumerate(groups)
                        if (a in g) == (b in g) and (c in g) == (d in g))
            assert len(ids) == 7
            seven.add(ids)
    assert len(seven) == 210
    eleven = {}
    for matching in matchings(tuple(range(8))):
        # An involution t -> (at+b)/(ct-a) exchanges all four pairs iff
        # the equations a(x+y)+b-cxy=0 admit an invertible solution.
        rows = []
        for i, j in matching:
            v, u = roots[i]
            z, w = roots[j]
            rows.append((-u * z - v * w, v * z, -u * w))
        (x, y, z), (u, v, w) = rows[:2]
        a, b, c = y*w-z*v, z*u-x*w, x*v-y*u
        assert a*a + b*c  # the unique involution of the first two disjoint pairs
        if any(a*x+b*y+c*z for x, y, z in rows):
            continue
        # A fixed unordered partition either preserves or swaps both bundles.
        ids = tuple(i for i, g in enumerate(groups)
                    if len({(j in g) == (k in g) for j, k in matching}) == 1)
        assert len(ids) == 11
        perm = [None] * 8
        for i, j in matching:
            perm[i], perm[j] = j, i
        eleven[tuple(perm)] = ids
    if dimension == 4:
        return set(eleven.values()) if eleven else seven
    assert dimension == 5
    fifteen = set(same_pair_cuts().values())
    # Two commuting involutions whose product also has no fixed root.
    for p, q in combinations(eleven, 2):
        pq = tuple(p[i] for i in q)
        if pq in eleven:
            assert pq == tuple(q[i] for i in p)
            both = set(eleven[p]) & set(eleven[q])
            assert len(both) == 7
            fifteen.add(tuple(sorted(set(eleven[p]) | set(eleven[q]))))
    return fifteen


def prism_cuts(roots, pair, ids):
    """All nine-point candidates: put the marked pair at 0 and infinity."""
    a, b = pair
    # Each root is a linear form (v,u); the projective point is (-u:v).
    def det(i, j):
        v, u = roots[i]
        z, w = roots[j]
        return u*z - v*w

    residual = [i for i in range(8) if i not in pair]
    x = {i: Q(det(i, a), det(i, b)) for i in residual}
    if set(x.values()) != {-y for y in x.values()}:
        return set()
    groups = [{0, *s} for s in combinations(range(1, 8), 3)]
    edges = {}
    for index in ids:
        first = groups[index]
        edges[index] = tuple(i for i in residual if (i in first) == (a in first))
        assert len(edges[index]) == 2
    results = set()
    for triple in combinations(residual, 3):
        if len({abs(x[i]) for i in triple}) != 3:
            continue
        selected = tuple(k for k, (i, j) in edges.items()
                         if x[i] == -x[j] or (i in triple) == (j in triple))
        assert len(selected) == 9
        results.add(selected)
    assert len(results) == 4
    return results


def scan_cuts(roots, points):
    """Inside each marked-pair hyperplane, compute its own four-flat maximum."""
    histogram = Counter()
    first = None
    for pair, ids in same_pair_cuts().items():
        assert full_closure(points, ids) == (5, ids)
        local = max_four_flats([points[i] for i in ids])
        winners = {tuple(ids[i] for i in candidate) for candidate in local}
        size = len(local[0])
        histogram[size] += 1
        assert size <= 9
        assert {w for w in winners if len(w) == 9} == prism_cuts(roots, pair, ids)
        if pair == (0, 1):
            first = min(winners)
    print(f"  28 marked pairs: {dict(sorted(histogram.items()))}; first pair: {first}")
    return histogram, first


def octic(name, values, *, verify_structure=False, dimension=4):
    roots = tuple((0, 1) if x is None else (Q(x).denominator, -Q(x).numerator)
                  for x in values)
    points = all_partitions(roots)
    results = max_flats(points, dimension)
    print(f"{name}, k={dimension}: maximum {len(results[0])}, {len(results)} attaining flats;"
          f" first indices {results[0]}")
    # This equality is tested for the listed examples, not presumed by the search.
    if verify_structure:
        assert set(results) == structural_families(roots, dimension)
    if dimension == 5:
        cuts = list(same_pair_cuts().values())
        sizes = {len(set(w) & set(c)) for w in results for c in cuts if w != c}
        print("  Nonconstant same-side intersection sizes:", sorted(sizes))
    return results


def twelve():
    roots = tuple((1, s * k) for k in (1, 9, 10, 5, 6, 11) for s in (-1, 1))
    stations = all_partitions(roots)
    assert len(stations) == 462
    # The ten partitions of the six roots in x=t^2, padded into degree six.
    small = all_partitions(tuple((1, -k**2) for k in (1, 9, 10, 5, 6, 11)))
    embedded = [tuple(h[4*(i//2) + j//2] if i % 2 == j % 2 == 0 else 0
                      for i in range(7) for j in range(7)) for h in small]
    P, unit = (1, 0, -91, 0), (0, 0, 0, 1)
    factors = tuple(combine(1, P, c, unit) for c in (-90, 90, -330, 330))
    assert product(*factors) == product(*roots)
    line = pairings(*factors)
    assert set(line) & set(embedded) == {line[0]}
    core = tuple(sorted(stations.index(h) for h in embedded))
    triple = tuple(sorted(stations.index(h) for h in line))
    extended = tuple(sorted(set(core) | set(triple)))
    assert len(core) == 10 and len(extended) == 12
    for ids, dim in ((core, 3), (triple, 1), (extended, 4)):
        assert full_closure(stations, ids) == (dim, ids)
    print("Degree 12: among 462 partitions the even three-flat has exactly 10;"
          " adjoining the triple gives exactly 12 in dimension 4.")
    print(f"  core {core}; triple {triple}")


def signs(*values):
    return tuple(sign * x for x in values for sign in (1, -1))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    twelve()
    regular_octagon()
    for name, values, expected in (
        ("Original octic", signs(2, Q(1, 2), 3, Q(1, 3)), 7),
        ("Symmetric 1..4", signs(1, 2, 3, 4), 7),
        ("Arithmetic progression", range(8), 7),
        ("Second reciprocal orbit", signs(4, Q(1, 4), Q(3, 5), Q(5, 3)), 7),
        ("Asymmetric", (0, 1, 3, 7, 12, 20, 31, 47), 7),
        ("Eight in one cut", (4, Q(-1, 2), -1, -2, Q(47, 11), 1, 2, 3), 8),
        ("Nine in one cut", (0, None, 1, 2, 3, -1, -2, -3), 9),
    ):
        if expected == 7:
            octic(name, values, verify_structure=True)
        octic(name, values, verify_structure=True, dimension=5)
        roots = tuple((0, 1) if x is None else (Q(x).denominator, -Q(x).numerator)
                      for x in values)
        totals, first = scan_cuts(roots, all_partitions(roots))
        assert len(first) == max(totals) == expected
