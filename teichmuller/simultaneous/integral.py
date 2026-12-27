"""Integer simple-cycle budgets on balanced integer marginals. Python 3.11+.

Default: (1234)+(135)+(45), with all budgets zero. Input matrix and
budget entries must be nonnegative integers. Vertices in JSON are 1-based.
This computes values, not decompositions. Support checks run only when M=0.
The default uses subset DP; --fast uses the structural parity test instead.
When present, support.omitted lists vertices missing from supported (n-1)-cycles.
A nonempty separator lists arcs meeting every supported free cycle evenly
but the supplied flow oddly (counted with multiplicity).
"""
import argparse
import json
from math import ceil
from pathlib import Path
from common import bits, parse, rational, report, require


def example():
    q = [[0] * 5 for _ in range(5)]
    for route in [(0, 1, 2, 3, 0), (0, 2, 4, 0), (3, 4, 3)]:
        for i, j in zip(route, route[1:]):
            q[i][j] += 1
    return q


def reduce_vector(basis, v):
    while v:
        p = v.bit_length() - 1
        if p not in basis:
            break
        v ^= basis[p]
    return v


def insert(basis, v):
    residual = reduce_vector(basis, v)
    if residual:
        basis[residual.bit_length() - 1] = residual


def support_space(q):
    """Return a basis of supported free cycle vectors, and charged omissions.

    The path space at (first, visited, last) is spanned by (edge mask, 1).
    The least significant bit is that extra coordinate. Appending edge e
    sends (x,b) to (x XOR b*e,b), a linear map even for b=0. Each basis has
    at most n(n-1)+1 rows; only consecutive subset sizes coexist.
    """
    n = len(q)
    adjacency = [sum(1 << j for j, v in enumerate(row) if v) for row in q]
    free = {}
    omitted = set()
    full = (1 << n) - 1
    for a in range(n):
        # Fix the smallest vertex of each cycle to remove cyclic duplicates.
        allowed = full ^ ((1 << (a + 1)) - 1)
        states = {(1 << a, a): {0: 1}}
        while states:
            following = {}
            for (mask, last), basis in states.items():
                if adjacency[last] & (1 << a):
                    if mask.bit_count() == n - 1:
                        omitted.add((full ^ mask).bit_length() - 1)
                    else:
                        close = 1 << (last * n + a)
                        for v in basis.values():
                            insert(free, (v >> 1) ^ (close if v & 1 else 0))
                for j in bits(adjacency[last] & allowed & ~mask):
                    extension = 1 << (last * n + j + 1)
                    target = following.setdefault((mask | (1 << j), j), {})
                    for v in basis.values():
                        insert(target, v ^ (extension if v & 1 else 0))
            states = following
    return free, omitted


def parity(q):
    n = len(q)
    return sum(1 << (i * n + j) for i, row in enumerate(q)
               for j, count in enumerate(row) if count % 2)


def separator(basis, v):
    """Return 0 for membership; otherwise a binary separating linear form."""
    residual = reduce_vector(basis, v)
    if not residual:
        return 0
    # Highest residual bit is not a pivot. Solve against successively
    # higher pivots to force orthogonality to every row of the basis.
    z = 1 << (residual.bit_length() - 1)
    for p in sorted(basis):
        if (basis[p] & z).bit_count() % 2:
            z |= 1 << p
    require((v & z).bit_count() % 2 == 1 and
            all((row & z).bit_count() % 2 == 0 for row in basis.values()),
            "invalid parity separator")
    return z


def solve(table, budget=None, fast=False):
    q = parse(table)
    n = len(q)
    require(all(x.denominator == 1 for row in q for x in row), "integer flow required")
    q = [list(map(int, row)) for row in q]
    if budget is None:
        budget = [0] * n
    require(isinstance(budget, (list, tuple)) and len(budget) == n,
            f"expected {n} budget values")
    t = list(map(rational, budget))
    require(all(x >= 0 and x.denominator == 1 for x in t),
            "nonnegative integer budgets required")
    t = list(map(int, t))
    fractional = report(q, t)
    M, D = int(fractional["M"]), int(fractional["D"])
    support = None
    if M > 0:
        I, D_Z = M, D
    elif fast:
        from fast_parity import fast_hole
        hole = fast_hole(q)
        I = int(hole is not None)
        support = {"backend": "fast_parity", "in_free_span": hole is None}
        D_Z = 0
        if hole is not None:
            omitted, marked = hole
            require(bool(omitted) and sum(q[i][j] for i, j in marked) % 2 == 1,
                    "invalid structural certificate")
            D_Z = int(not any(t[i] for i in omitted))
            support["omitted"] = [i + 1 for i in sorted(omitted)]
            support["separator"] = [[i + 1, j + 1] for i, j in sorted(marked)]
    else:
        free, omitted = support_space(q)
        z = separator(free, parity(q))
        I = int(z != 0)
        D_Z = int(I == 1 and not any(t[i] for i in omitted))
        support = {"backend": "subset_dp", "free_rank": len(free), "in_free_span": not z,
                   "omitted": [i + 1 for i in sorted(omitted)],
                   "separator": [[p // n + 1, p % n + 1] for p in bits(z)]}
    return {"table": q, "budget": t,
            "U": list(map(int, fractional["U"])),
            "P": [list(map(int, row)) for row in fractional["P"]],
            "M": M, "F": str(fractional["F"]), "D": D,
            "I": I, "F_Z": ceil(fractional["F"]) if M else I,
            "D_Z": D_Z, "fractional_feasible": D == 0,
            "integer_feasible": D_Z == 0, "support": support}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--table", type=Path, help="square JSON array")
    cli.add_argument("--fast", action="store_true", help="use the structural parity test")
    cli.add_argument("--budget", nargs="+", help="n integers separated by spaces or commas")
    args = cli.parse_args()
    try:
        table = json.loads(args.table.read_text("utf-8-sig")) if args.table else example()
        budget = None if not args.budget else [
            item for token in args.budget for item in token.split(",") if item]
        print(json.dumps(solve(table, budget, fast=args.fast), indent=2))
    except (OSError, ValueError, TypeError, ZeroDivisionError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
