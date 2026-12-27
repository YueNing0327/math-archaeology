"""Exact sign-test certificates for design.md (no third-party packages)."""
from collections import defaultdict, deque
from itertools import combinations
if __package__:
    from .verify import exact_rank
else:
    from verify import exact_rank


def items(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def labels(travel):
    """Bit masks for incidence columns in a bipartite travel graph."""
    index = {}
    result = []
    for left, right in travel:
        u = index.setdefault((0, left), len(index))
        v = index.setdefault((1, right), len(index))
        result.append((1 << u) | (1 << v))
    return result


def boundary(edge_set, incidence):
    result = 0
    for i in items(edge_set):
        result ^= incidence[i]
    return result


def reachable(n, sensors):
    """BFS on even subsets of arms. Values are minimum numbers of sensors used."""
    if sensors is None:
        return {s: s.bit_count()//2 for s in range(1 << n) if not s.bit_count() % 2}
    steps = [(1 << i) ^ (1 << j) for i, j in sensors]
    distance = {0: 0}
    todo = deque([0])
    while todo:
        old = todo.popleft()
        for p in steps:
            new = old ^ p
            if new not in distance:
                distance[new] = distance[old]+1
                todo.append(new)
    return distance


def families(travel, sensors=None, movable=0):
    incidence = labels(travel)
    distance = reachable(len(travel), sensors)
    classes = defaultdict(list)
    for f in distance:
        classes[boundary(f, incidence), f & movable].append(f)
    cycles = classes[0, 0]
    assert all(len(value) == len(cycles) for value in classes.values())
    girth = min((distance[z] for z in cycles if z), default=None)
    first = (girth+1)//2 if girth is not None else None
    return distance, classes, first


def full_rank_mod_three(rows, columns):
    """A nonzero minor mod 3 is nonzero over Q. Signs are evaluated as +/-1."""
    pivots = {}
    for f in columns:
        vector = [1 if (r & f).bit_count() % 2 == 0 else 2 for r in rows]
        for i in range(len(vector)):
            value = vector[i]
            if value == 0:
                continue
            if i not in pivots:
                pivots[i] = [(v*value) % 3 for v in vector]
                break
            vector = [(a-value*b) % 3 for a, b in zip(vector, pivots[i])]
        else:
            return False
    return True


def verify_grid():
    assert not full_rank_mod_three([0, 1], [6, 12])  # identical all-positive columns
    assert full_rank_mod_three([0, 1], [1, 2])
    # Arm ID 3*i+j. Set the first row/column positive.
    travel = [(i, j) for i in range(3) for j in range(3)]
    free = [4, 5, 7, 8]
    distance, classes, first = families(travel)
    assert first == 1
    plans = {1: [0, 6, 11], 2: [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12],
             3: list(range(16))}
    for d, plan in plans.items():
        rows = [sum(1 << free[i] for i in items(mask)) for mask in plan]
        groups = [[f for f in bucket if distance[f] <= d] for bucket in classes.values()]
        lower_bound = max(map(len, groups))
        assert len(rows) == lower_bound
        for group in groups:
            assert full_rank_mod_three(rows, group), (d, group)
            columns = [[(-1)**((r & f).bit_count()) for r in rows] for f in group]
            assert exact_rank(columns) == len(group), (d, group)
        print("degree", d, "minimum", lower_bound, "test rows", plan,
              "column counts", sorted(map(len, groups)))


def verify_sparse():
    travel = [(i, j) for i in range(2) for j in range(2)]
    pairs = list(combinations(range(4), 2))
    counts = defaultdict(int)
    for mask in range(1 << len(pairs)):
        sensors = [pairs[i] for i in items(mask)]
        for movable in range(16):
            distances, groups, first = families(travel, sensors, movable)
            # Direct collision check without taking a minimum over cycles.
            actual = min((max(distances[x], distances[y]) for bucket in groups.values()
                          for x, y in combinations(bucket, 2)), default=None)
            assert first == actual
            if not movable:
                counts[first] += 1
    print("4 arms: 64 sensor graphs x 16 mobility masks; fixed-branch first degrees", dict(counts))
    assert families(travel, [(0, 1), (0, 2), (0, 3)])[2] == 2
    assert families(travel, [(0, 1), (2, 3)])[2] == 1
    assert families(travel, [(0, 1), (0, 2)])[2] is None


def linear_plan(rows, columns):
    """Indices start at 0. Row t is a bitmask of the elbows to reverse."""
    size = max(rows, columns)
    odd = size if size % 2 else size-1
    return [sum(1 << (i*columns+j) for i in range(rows) for j in range(columns)
                if i < odd and j < odd and (i+j) % odd == t)
            for t in range(size)]


def verify_rectangles():
    count = 0
    for r in range(2, 13):
        for s in range(2, 13):
            travel = [(i, j) for i in range(r) for j in range(s)]
            cols = labels(travel)
            plan = linear_plan(r, s)
            groups = defaultdict(list)
            for i, j in combinations(range(r*s), 2):
                groups[cols[i] ^ cols[j]].append((1 << i) | (1 << j))
            assert max(map(len, groups.values())) == len(plan)
            for group in groups.values():
                vectors = [[(-1)**((f & test).bit_count()) for test in plan] for f in group]
                assert exact_rank(vectors) == len(group), (r, s, group)
            count += 1
    print("Linear design: exact column ranks on", count, "rectangles (2..12 per side)")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not use -O; the checks require assertions.")
    verify_sparse()
    verify_grid()
    verify_rectangles()
