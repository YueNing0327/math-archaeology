"""One omitted pair, or every pair optimized separately (single.md).

Python 3.11+, standard library. Input: balanced JSON matrix n >= 5, zero
diagonal, nonnegative integers or quoted rationals. Vertices are 1-based.
The default positive integral table has U=2/3 on pair 7,8. --all reports
symmetric matrices of separate optima, NOT simultaneous optima.
U is exact fractional cost; I is only returned on integral tables.
No simplex, unit expansion, or exhaustive permutation search.
"""
import argparse
from fractions import Fraction as Q
from math import ceil, lcm
from pathlib import Path
import json


def require(ok, message):
    if not ok:
        raise ValueError(message)


def example():
    m, k, N = 6, 3, 20
    q = [[int(i != j) for j in range(m+2)] for i in range(m+2)]
    for i in range(m):
        q[i][(i+1) % m] += N*(2*k-1)
        if i < 2*k:
            x = m+i%2
            q[i][x] += N
            q[x][i] += N
    return q


def parse(rows):
    require(type(rows) is list and len(rows) >= 5, "expected at least five rows")
    n = len(rows)
    require(all(type(row) is list and len(row)==n for row in rows), "not a square matrix")
    require(all(type(x) in (str, int, Q) for row in rows for x in row),
            "use integers or quoted exact fractions/decimals")
    q = [[Q(x) for x in row] for row in rows]
    for i, row in enumerate(q):
        require(row[i]==0 and min(row)>=0, "nonnegative flow with zero diagonal required")
        require(sum(row)==sum(other[i] for other in q), f"unbalanced vertex {i+1}")
    scale = lcm(*(x.denominator for row in q for x in row))
    return [[int(x*scale) for x in row] for row in q], scale


def candidates(q):
    """Peel a balanced flow. Prefer short cycles whenever a target has a chord."""
    n = len(q)
    flow = [row[:] for row in q]
    out = [[0]*n for _ in q]
    slot = [[-1]*n for _ in q]
    degree = [0]*n
    seen = [[False]*n for _ in q]
    for i, row in enumerate(flow):
        for j in range(n-1, -1, -1):
            if row[j]:
                out[i][degree[i]] = j
                slot[i][j] = degree[i]
                degree[i] += 1
    for source in range(n):
        while degree[source]:
            positions = [-1]*n
            path = [0]*n
            u, step = source, 0
            while positions[u] < 0:
                positions[u] = step
                path[step] = u
                step += 1
                u = out[u][degree[u]-1]
            cycle = path[positions[u]:step]
            if len(cycle)==n-2:
                outside = [i for i in range(n) if positions[i]<positions[u]]
                a, b = outside
                # Among four successors at least one is a chord.
                for i, tail in enumerate(cycle):
                    nxt = cycle[(i+1)%len(cycle)]
                    head = next((out[tail][j] for j in range(min(degree[tail],4))
                                 if out[tail][j] not in (nxt,a,b)), None)
                    if head is not None:
                        j = positions[head]-positions[u]
                        cycle = cycle[j:i+1] if j<i else cycle[j:]+cycle[:i+1]
                        break
                else:
                    if not seen[a][b]:
                        # Subsequent cycles on this same point set cannot
                        # differ in orientation: its only remaining arcs are H.
                        seen[a][b] = True
                        shift = cycle.index(min(cycle))
                        yield (a,b), cycle[shift:]+cycle[:shift]
            edges = list(zip(cycle,cycle[1:]+cycle[:1]))
            weight = min(flow[i][j] for i,j in edges)
            for i,j in edges:
                flow[i][j] -= weight
                if flow[i][j]==0:
                    degree[i] -= 1
                    last = out[i][degree[i]]
                    out[i][slot[i][j]] = last
                    slot[i][last] = slot[i][j]
                    slot[i][j] = -1


def cuts(q, cycle, x):
    """Pay for row origins before t and column destinations after t."""
    acc = sum(q[x][i] for i in cycle)
    result = []
    for i in cycle:
        acc -= q[x][i]
        result.append(acc)
        acc += q[i][x]
    return result


def transport(A, B, ab, ba):
    """Formula (6), O(m^2) arithmetic and storage including reconstruction."""
    m = len(A)
    limit = m//2
    best, t = min((Q(a+b), i) for i, (a,b) in enumerate(zip(A,B)))
    witness = {"cut_position": t+1}
    for seam in (0,1):
        # State = (number of rises, current bit). Closure fixes final bit.
        cost = [[None,None] for _ in range(limit+1)]
        cost[0][seam] = ba if seam else ab
        history = []
        for rise, fall in zip(A,B):
            new = [[None,None] for _ in range(limit+1)]
            pred = [[None,None] for _ in range(limit+1)]
            for k, row in enumerate(cost):
                for bit, value in enumerate(row):
                    if value is None:
                        continue
                    for nxt in (0,1):
                        count = k + (nxt>bit)
                        if count>limit:
                            continue
                        score = value + (rise if nxt>bit else fall if bit>nxt else 0)
                        if new[count][nxt] is None or new[count][nxt]>score:
                            new[count][nxt] = score
                            pred[count][nxt] = bit
            history.append(pred)
            cost = new
        value, k = min((Q(cost[k][seam],k),k) for k in range(1,limit+1)
                       if cost[k][seam] is not None)
        if value < best:
            bits = []
            count, bit = k, seam
            for pred in reversed(history):
                bits.append(str(bit))
                previous = pred[count][bit]
                count -= (bit>previous)
                bit = previous
            require(count==0 and bit==seam, "inconsistent binary path")
            witness = {"word":"".join(reversed(bits)), "rises":k}
            best = value
    return best, witness


def evaluate(q, scale, pair, H):
    a,b = pair
    L = q[H[-1]][H[0]] - sum(q[i][j] for r,i in enumerate(H) for j in H[r+2:])
    W, cut = transport(cuts(q,H,a), cuts(q,H,b), q[a][b], q[b][a])
    U = max(Q(0), Q(L)-W)/scale
    result = {"pair":[a+1,b+1], "U":U,
              "forced_cycle":[i+1 for i in H] if U else None}
    if U:
        result["score"] = {"L":Q(L,scale), "W":W/scale, **cut}
    if scale==1:
        result["I"] = ceil(U)
        result["copies"] = U.denominator
    return result


def solve(table, pair=None, *, all_pairs=False):
    """pair uses two one-based vertices. By default analyze n-1 and n."""
    q, scale = parse(table)
    n = len(q)
    meta = {"vertices":n,"integer_input":scale==1}
    if not all_pairs:
        if pair is None:
            pair = (n-1,n)
        require(isinstance(pair,(list,tuple)) and len(pair)==2 and
                all(type(v) is int and 1<=v<=n for v in pair) and pair[0]!=pair[1],
                "pair must contain two distinct one-based vertex numbers")
        wanted = tuple(x-1 for x in sorted(pair))
        for candidate, H in candidates(q):
            if candidate==wanted:
                return {**meta, **evaluate(q,scale,candidate,H)}
        result = {**meta, "pair":sorted(pair), "U":Q(0), "forced_cycle":None}
        if scale==1:
            result.update(I=0,copies=1)
        return result
    require(pair is None, "specify one pair or all pairs, not both")
    U = [[Q(0)]*n for _ in q]
    forced = []
    for (a,b),H in candidates(q):
        single = evaluate(q,scale,(a,b),H)
        if single["U"]:
            forced.append(single)
            U[a][b] = U[b][a] = single["U"]
    result = {**meta, "U":U, "forced":sorted(forced,key=lambda t:t["pair"])}
    if scale==1:
        result["I"] = [[ceil(x) for x in row] for row in U]
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--table", type=Path, help="square flow JSON; default: positive 8-point example")
    group = cli.add_mutually_exclusive_group()
    group.add_argument("--pair", nargs=2, type=int, metavar=("A","B"), help="default: n-1 n")
    group.add_argument("--all", action="store_true", help="all separately optimized pairs")
    args = cli.parse_args()
    try:
        table = json.loads(args.table.read_text("utf-8-sig")) if args.table else example()
        result = solve(table, args.pair, all_pairs=args.all)
        print(json.dumps(result, default=str, indent=2))
    except (OSError, ValueError, TypeError, ZeroDivisionError) as exc:
        cli.error(str(exc))


if __name__=="__main__":
    main()
