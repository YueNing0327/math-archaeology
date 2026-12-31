"""No-repeat teams: grouped load feasibility and minimum one-use substitutes.
SPDX-License-Identifier: Apache-2.0. No third-party dependencies. Labels start at 0.
"""
from __future__ import annotations
import argparse
import json
from collections import Counter
from itertools import combinations
from math import comb, isqrt
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from triads import realize


def _nat(x):
    return type(x) is int and x >= 0


def _group(values, n, size=None):
    result = tuple(values)
    if not all(_nat(i) and i < n for i in result) or len(set(result)) != len(result):
        raise ValueError(f"expected distinct indices in [0,{n}): {result}")
    if size is not None and len(result) != size:
        raise ValueError(f"expected {size} indices: {result}")
    return tuple(sorted(result))


def residual(n, blocks, anchor, excluded=()):
    """Fix two labels, forbid the other named labels, then drop the anchors."""
    if not _nat(n):
        raise ValueError("invalid universe size")
    anchors = set(_group(anchor, n, 2))
    ban = set(_group(excluded, n))
    if ban & anchors:
        raise ValueError("an anchor cannot be excluded")
    quads, triples, loads = set(), [], [0] * n
    for block in blocks:
        row = _group(block, n, 5)
        for q in combinations(row, 4):
            if q in quads:
                raise ValueError(f"repeated four-set: {q}")
            quads.add(q)
        if anchors.issubset(row) and not ban.intersection(row):
            triple = sorted(set(row) - anchors)
            triples.append(triple)
            for i in triple:
                loads[i] += 1
    return {"loads": loads, "triples": triples}


def _ceil(x, y):
    return -(-x // y)


def _normalize(loads, k, forbidden):
    d = tuple(loads)
    if not all(map(_nat, d)) or not _nat(k) or k < 2:
        raise ValueError("require nonnegative integer loads and integer group size k >= 2")
    blocked = [0] * len(d)
    for edge in forbidden:
        i, j = _group(edge, len(d), 2)
        blocked[i] |= 1 << j
        blocked[j] |= 1 << i
    active = sorted((i for i in range(len(d)) if d[i]), key=lambda i: (-d[i], i))
    return d, active, blocked


def _bounds(d, active, blocked, k):
    """Per-rule lower bounds on the number of groups, even with extra people."""
    total = sum(d)
    pairs = sum(comb(a, 2) for a in d)
    r = (1 + isqrt(1 + 8 * pairs)) // 2 if pairs else 0
    bounds = {"slots": {"groups": _ceil(total, k)},
              "max_load": {"groups": max(d, default=0)},
              "dual_pairs": {"groups": r + int(comb(r, 2) < pairs)}}
    for name in ("shadow", "pair"):
        bounds[name] = {"groups": 0}
    volume = edges = mask = 0
    for s, idx in enumerate(active, 1):
        edges += s - 1 - (blocked[idx] & mask).bit_count()
        mask |= 1 << idx
        volume += d[idx]
        outside = sum(min((k - 1) * d[j], s - (blocked[j] & mask).bit_count())
                      for j in active[s:])
        deficit = (k - 1) * volume - 2 * edges - outside
        extra = max(0, _ceil(deficit, min(k - 1, s)))
        lower = _ceil(total + extra, k)
        if lower > bounds["shadow"]["groups"]:
            bounds["shadow"] = dict(groups=lower, subset=active[:s], volume=volume,
                                    internal_pairs=edges, outside=outside, extra=extra)
        for q in range(1, min(k - 1, s) + 1):
            lower = _ceil(q * volume - edges, comb(q + 1, 2))
            if lower > bounds["pair"]["groups"]:
                bounds["pair"] = dict(groups=lower, subset=active[:s], volume=volume,
                                      internal_pairs=edges, q=q)
    return bounds


def _indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def _peel(d, active, blocked, k):
    """A full-load label must meet every permitted neighbour, if no substitutes exist."""
    m = sum(d) // k
    budget = m
    past = []
    current = list(d)
    while active:
        mask = sum(1 << i for i in active)
        pivot = next((i for i in active if (k-1)*current[i] ==
                      len(active)-1-(blocked[i] & mask).bit_count()), None)
        if pivot is None:
            break
        past.append(pivot)
        budget -= current[pivot]
        current[pivot] = 0
        for j in active:
            if j != pivot and not (blocked[pivot] & (1 << j)):
                current[j] -= 1
        active = sorted((j for j in active if current[j]), key=lambda i: (-current[i], i))
        after = _bounds(current, active, blocked, k)
        rule = max(after, key=lambda r: after[r]["groups"])
        if after[rule]["groups"] > budget:
            return dict(groups=m+1, pivots=past, remaining=current, available=budget,
                        rule=rule, witness=after[rule])
    return {"groups": 0}


def _split(d, active, blocked):
    """Universal single-use labels can fill any slots; forced singletons compress large loads."""
    mask = sum(1 << i for i in active)
    spare = [i for i in active if d[i] == 1 and not blocked[i] & mask]
    free = set(spare)
    core = [i for i in active if i not in free]
    mask = sum(1 << i for i in core)
    count = Counter()
    todo = []
    for i in core:
        work = min(d[i], len(core) - 1 - (blocked[i] & mask).bit_count())
        if d[i] > work:
            count[1 << i] = d[i] - work
        if work:
            todo.append((i, work))
    todo.sort(key=lambda p: (-p[1], p[0]))
    return spare, count, todo


def _greedy(todo, blocked, k):
    bins = []
    for i, need in todo:
        used = blocked[i]
        for j, row in enumerate(bins):
            if row.bit_count() < k and not row & used:
                bins[j] |= 1 << i
                used |= row
                need -= 1
                if not need:
                    break
        bins += [1 << i] * need
    return bins


class _Limit(Exception):
    pass


def _target(todo, blocked, k, b, tick):
    """Place each person in distinct bins, quotienting by permutations of the bins."""
    seen = set()
    def visit(pos, bins):
        tick()
        if pos == len(todo):
            return bins
        key = (pos, bins)
        if key in seen:
            return None
        seen.add(key)
        i, cnt = todo[pos]
        empty = bins.count(0)
        choices = sorted({z for z in bins if z and z.bit_count() < k and not z & blocked[i]},
                         key=lambda z: (-z.bit_count(), z))
        if empty + len(choices) < cnt:
            return None

        def select(start, need, used, chosen):
            tick()
            if need and len(choices) - start + empty >= need:
                for p in range(start, len(choices)):
                    tick()
                    row = choices[p]
                    if not row & used:
                        yield from select(p + 1, need - 1, used | row, chosen + (row,))
            if need <= empty:
                yield chosen + (0,) * need

        for subset in select(0, cnt, 0, ()):
            rows = list(bins)
            for row in subset:
                rows[rows.index(row)] |= 1 << i
            ans = visit(pos + 1, tuple(sorted(rows)))
            if ans is not None:
                return ans
        return None
    return visit(0, (0,) * b)


def _pack(count, spare, k, m):
    count = count.copy()
    if m > sum(count.values()):
        count[0] = m - sum(count.values())
    pool = spare[::-1]
    for mask in list(count):
        seats = k - mask.bit_count()
        while pool and seats and count[mask]:
            count[mask] -= 1
            full = mask
            for _ in range(min(seats, len(pool))):
                full |= 1 << pool.pop()
            count[full] += 1
    if pool:
        raise RuntimeError("not enough seats")
    return [{"members": list(_indices(mask)), "repeat": reps}
            for mask, reps in sorted(count.items()) if reps]


def verify_plan(loads, plan, k=3, forbidden=()):
    """Recount a compressed witness without expanding one-use labels or repeated rows."""
    d, _, blocked = _normalize(loads, k, forbidden)
    rest, pairs, extra = list(d), set(), 0
    for item in plan:
        row = _group(item["members"], len(d))
        copies = item["repeat"]
        if not _nat(copies) or copies == 0 or len(row) > k:
            raise ValueError("invalid row multiplicity/size")
        for i in row:
            rest[i] -= copies
        for i, j in combinations(row, 2):
            if (i, j) in pairs or copies > 1 or blocked[i] & (1 << j):
                raise ValueError(f"forbidden or repeated pair {(i,j)}")
            pairs.add((i, j))
        extra += copies * (k - len(row))
    if any(rest):
        raise ValueError(f"unmet loads: {rest}")
    return extra


def repair(loads, k=3, forbidden=(), budget=100000):
    """Minimum one-use substitutes or a certified interval. Never equate resource limits with impossibility."""
    if not _nat(budget):
        raise ValueError("invalid search budget")
    bans = [tuple(edge) for edge in forbidden]
    d, active, blocked = _normalize(loads, k, bans)
    bounds = _bounds(d, active, blocked, k)
    total = sum(d)
    lo = max(x["groups"] for x in bounds.values())
    if total == lo * k:
        bounds["peel"] = _peel(d, active, blocked, k)
        lo = max(lo, bounds["peel"]["groups"])
    spare, forced, todo = _split(d, active, blocked)
    free = set(spare)
    core = [i for i in active if i not in free]
    edges = [(i, j) for i, j in combinations(core, 2) if not blocked[i] & (1 << j)]
    core_lower = sum(d[i] for i in core) - len(edges)
    bounds["core"] = {"groups": max(core_lower, 0), "subset": core, "internal_pairs": len(edges)}
    fixed = sum(forced.values())
    lo = max(lo, core_lower, fixed + _ceil(sum(x for _, x in todo), k))
    bounds["forced"] = dict(groups=fixed + _ceil(sum(x for _, x in todo), k))
    if sum(x for _, x in todo) == 2 * len(edges):
        greedy = [(1 << i) | (1 << j) for i, j in edges]
    else:
        greedy = _greedy(todo, blocked, k)
    hi = max(fixed + len(greedy), _ceil(total, k))
    if lo > hi:
        raise RuntimeError("inconsistent bounds")
    certified = []
    seed_path = None
    if k == 3 and not bans:
        while lo < hi and len(active) + 3*lo - total <= 19:
            proof = realize(list(d) + [1] * (3*lo - total))
            if proof["status"] == "yes":
                seed_path = {"source":proof["source"],"moves":proof["moves"]}
                greedy = [sum(1 << i for i in team if i < len(d)) for team in proof["teams"]]
                spare, forced, hi = [], Counter(), lo
                break
            if proof["status"] != "no":
                break
            certified.append({"groups":lo, "failure":proof["obstruction"]})
            lo += 1
        if certified:
            bounds["recursion"] = {"groups":lo, "rejected":certified}
    steps = 0
    def tick():
        nonlocal steps
        if steps >= budget:
            raise _Limit
        steps += 1

    cut_lower = lo
    stopped = None
    while lo < hi:
        try:
            found = _target(todo, blocked, k, lo - fixed, tick)
        except _Limit:
            stopped = "budget"
            break
        except RecursionError:
            stopped = "recursion"
            break
        if found is not None:
            greedy = found
            hi = lo
            break
        lo += 1
    plan = _pack(forced + Counter(greedy), spare, k, hi)
    if verify_plan(d, plan, k, bans) != hi * k - total:
        raise RuntimeError("witness mismatch")
    return dict(group_size=k, loads=list(d), forbidden=sorted([list(sorted(x)) for x in bans]),
                groups=[lo, hi], extras=[lo * k - total, hi * k - total],
                without_extra="yes" if hi * k == total else "no" if lo * k > total else "unknown",
                exact=lo == hi, bounds=bounds, ruled_out_by_search=[cut_lower, lo - 1] if lo > cut_lower else [],
                steps=steps, stopped=stopped, transfer=seed_path, plan=plan)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("loads", help="comma-separated nonnegative integers")
    cli.add_argument("-k", type=int, default=3, help="group size")
    cli.add_argument("--ban", action="append", default=[], help="forbid a pair, e.g. --ban 0,1")
    cli.add_argument("--budget", type=int, default=100000, help="maximum search ticks; 0: inequalities + greedy only")
    args = cli.parse_args()
    def parse(s):
        return [int(x) for x in s.split(",")]
    print(json.dumps(repair(parse(args.loads), args.k, list(map(parse, args.ban)), args.budget), indent=2))
