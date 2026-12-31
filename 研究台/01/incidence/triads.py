"""Degree profiles of triples with no repeated pair. Pure Python, no dependencies.
SPDX-License-Identifier: Apache-2.0. 'unknown' is not a rejection.
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations, accumulate
import json
from pathlib import Path

SEEDS = Path(__file__).with_name("seeds19.jsonl")


def obstruction(sorted_positive):
    """Input nonincreasing, all positive. Return the first failed cut, or None.
    Necessary at all sizes. Also sufficient through 19 active labels (verify_profiles.py).
    """
    d = tuple(sorted_positive)
    if sum(d) % 3:
        return {"rule": "volume", "volume": sum(d)}
    depth = 0
    while d:
        n = len(d)
        # For s=1..n, a tail entry contributes min(s, 2*d_i).
        # The first split entries have 2*d_i >= s. The split moves only left.
        split = n
        prefix = [0, *accumulate(d)]
        for s in range(1, n+1):
            while split and 2*d[split-1] < s:
                split -= 1
            stop = max(split, s)
            lhs = 2*prefix[s]
            rhs = s*(s-1) + s*(stop-s) + 2*(prefix[n]-prefix[stop])
            if lhs > rhs:
                return dict(rule="shadow", depth=depth, residual=list(d),
                            prefix=s, lhs=lhs, rhs=rhs)
        m = 2*d[0]
        d = tuple(sorted((x - int(i <= m) for i, x in enumerate(d[1:],1)
                          if i > m or x > 1), reverse=True))
        depth += 1
    return None


def dominates(left, right):
    """Both loads nonincreasing, of equal sum; missing entries count as zeros."""
    return len(left) <= len(right) and all(x >= y for x,y in zip(accumulate(left),accumulate(right)))


@lru_cache(maxsize=1)
def seeds():
    data = {}
    for line in SEEDS.read_text(encoding="utf8").splitlines():
        d, groups = json.loads(line)
        data.setdefault(sum(d), []).append((tuple(d), tuple(map(tuple, groups))))
    return data


def check_teams(d, groups):
    """Independent of the recursive cuts and transfer mechanism."""
    count = Counter()
    pairs = set()
    for group in groups:
        if len(group) != 3 or len(set(group)) != 3:
            raise ValueError("not a triple")
        if not all(type(i) is int and 0 <= i < len(d) for i in group):
            raise ValueError("index outside the universe")
        count.update(group)
        for edge in combinations(sorted(group), 2):
            if edge in pairs:
                raise ValueError(f"repeated pair: {edge}")
            pairs.add(edge)
    if [count[i] for i in range(len(d))] != list(d):
        raise ValueError("wrong profile")


def transfer(groups, i, j):
    """Move one occurrence of i to j, assuming load(i) > load(j).
    Common groups are frozen. Swap i,j along one whole alternating path.
    """
    left = [p for p, r in enumerate(groups) if i in r and j not in r]
    right = [p for p, r in enumerate(groups) if j in r and i not in r]
    if len(left) <= len(right):
        raise ValueError("need higher load at source")
    other = {x:p for p in right for x in groups[p] if x != j}
    adj = {p:[] for p in left+right}
    for p in left:
        for x in groups[p]:
            if x in other:
                adj[p].append(other[x])
                adj[other[x]].append(p)
    visited = set()
    for p in left:
        if p in visited:
            continue
        todo = [p]
        component = []
        excess = 0
        while todo:
            v = todo.pop()
            if v in visited:
                continue
            visited.add(v)
            component.append(v)
            excess += 1 if i in groups[v] else -1
            todo.extend(adj[v])
        if excess == 1:
            for v in component:
                groups[v] = tuple(j if x==i else i if x==j else x for x in groups[v])
            return
    raise RuntimeError("missing alternating path")


def balance(source, groups, target):
    """Transform a dominating witness into an explicit witness for target."""
    if sum(source) != sum(target) or not dominates(source, target):
        raise ValueError("source does not dominate target")
    current = list(source) + [0]*(len(target)-len(source))
    result = list(groups)
    moves = 0
    for j, goal in enumerate(target):
        while current[j] < goal:
            i = next(i for i in range(j) if current[i] > target[i])
            transfer(result, i, j)
            current[i] -= 1
            current[j] += 1
            moves += 1
    check_teams(target, result)
    return result, moves


def realize(loads):
    d = list(loads)
    if any(type(x) is not int or x < 0 for x in d):
        raise ValueError("expected nonnegative integer loads")
    order = sorted((i for i, x in enumerate(d) if x), key=lambda i: (-d[i], i))
    target = tuple(d[i] for i in order)
    if not order:
        return dict(status="yes", teams=[], source=[], moves=0)
    failure = obstruction(target)
    if failure:
        return dict(status="no", obstruction=failure)
    for source, rows in seeds().get(sum(target), ()):
        if dominates(source,target):
            result, moves = balance(source,rows,target)
            labelled = [sorted(order[x] for x in row) for row in result]
            check_teams(d, labelled)
            return dict(status="yes", teams=labelled, source=list(source), moves=moves)
    if len(target) <= 19:
        raise RuntimeError("missing certificate; verify seeds19.jsonl")
    return dict(status="unknown", reason="no dominating seed; >19 active labels")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("loads", help="comma-separated nonnegative integers")
    print(json.dumps(realize([int(x) for x in cli.parse_args().loads.split(",")]), indent=2))
