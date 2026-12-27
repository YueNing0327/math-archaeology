"""Support test for the M=0 case of parity.md. Standard library only.

Input vertices, returned omissions and returned separator arcs are 0-based.
The fractional optimum M=0 is a precondition, not tested by this module.
"""
from collections import deque
from itertools import combinations


def _shortest(outgoing, x, y, start, end):
    """One shortest directed path after deleting the two branches."""
    predecessor = [-1] * len(outgoing)
    predecessor[start] = start
    queue = deque([start])
    while queue:
        u = queue.popleft()
        if u == end:
            path = [u]
            while u != start:
                u = predecessor[u]
                path.append(u)
            return path[::-1]
        for v in outgoing[u]:
            if v != x and v != y and predecessor[v] < 0:
                predecessor[v] = u
                queue.append(v)
    return []


def _certificate(q, arcs, x, y, chain):
    """Check the three support conditions and the parity of the whole flow."""
    r = len(chain)
    if any(not q[a][chain[0]] or not q[chain[-1]][a] for a in (x, y)):
        return None
    if any(not q[u][v] for u, v in zip(chain, chain[1:])):
        return None
    # Chain positions 1..r; a branch has position 0 when leaving it and
    # position r+1 when entering it. Branch-to-branch arcs are separate.
    position = [0] * len(q)
    for i, u in enumerate(chain, 1):
        position[u] = i
    jumps = set()
    backward = []
    marked = set()
    for u, v in arcs:
        i, j = position[u], position[v]
        if not i and not j:
            marked.add((u, v))
            continue
        j = j or r + 1
        if i > j:
            backward.append((i, j))
            continue
        if j - i not in (1, 2):
            return None
        jump = j - i == 2
        if jump:
            jumps.add(i + 1)
        if (i == 0) != jump:
            marked.add((u, v))
    if not jumps or max(jumps) - min(jumps) > 1:
        return None
    interior = jumps - {1, r}
    if not interior:
        return None
    for w in interior:
        if (any(j < w <= i for i, j in backward)
                and any(j <= w < i for i, j in backward)):
            return None
    if sum(q[u][v] & 1 for u, v in marked) % 2 == 0:
        return None
    omitted = {x, y} | {chain[w - 1] for w in jumps}
    return omitted, marked


def fast_hole(q: list[list[int]]) -> tuple[set[int], set[tuple[int, int]]] | None:
    """Assuming M=0, return None for a free table, (omissions, marks) for a hole.

    Marks evaluate to the fee modulo two on every supported simple cycle
    and to one on q. After reading the matrix, the support/parity algorithm
    takes O(n**3) time and O(n**2) space. It does not enumerate cycles.
    """
    n = len(q)
    if n < 4 or any(len(row) != n for row in q):
        raise ValueError("expected an n-by-n flow with n >= 4")
    outgoing = [[] for _ in range(n)]
    incoming = [[] for _ in range(n)]
    balance = [0] * n
    arcs = []
    for i, row in enumerate(q):
        for j, count in enumerate(row):
            if not isinstance(count, int) or count < 0 or (i == j and count):
                raise ValueError("expected nonnegative integers and zero diagonal")
            if count:
                outgoing[i].append(j)
                incoming[j].append(i)
                arcs.append((i, j))
                balance[i] += count
                balance[j] -= count
    if any(balance):
        raise ValueError("expected balanced flow")
    if n == 4:
        if sum(q[u][v] & 1 for u, v in arcs) % 2:
            return set(range(n)), set(arcs)
        return None

    # A true branch has the other branch as a neighbor in both directions.
    # The only remaining possible neighbors are the chain endpoint and,
    # for a boundary jump, its immediate neighbor.
    candidates = [i for i in range(n)
                  if 2 <= len(outgoing[i]) <= 3 and 2 <= len(incoming[i]) <= 3]
    for x, y in combinations(candidates, 2):
        # Each candidate has at most three outgoing arcs, so only O(n)
        # branch pairs get through this test.
        if not q[x][y] or not q[y][x]:
            continue
        for start in outgoing[x]:
            if start == y or not q[y][start]:
                continue
            for end in incoming[x]:
                if end in (start, y) or not q[end][y]:
                    continue
                path = _shortest(outgoing, x, y, start, end)
                # There is at least one internal skip. Any shortest path
                # skips exactly one point, keeping all other points in order.
                if len(path) != n - 3:
                    continue
                missing, = set(range(n)).difference(path, (x, y))
                for index in range(1, len(path)):
                    # Valid gaps are adjacent: if i+2 <= j then the path
                    # from path[i-1] via missing to path[j] is a shortcut.
                    if not q[path[index-1]][missing] or not q[missing][path[index]]:
                        continue
                    chain = path[:index] + [missing] + path[index:]
                    result = _certificate(q, arcs, x, y, chain)
                    if result is not None:
                        return result
    return None
