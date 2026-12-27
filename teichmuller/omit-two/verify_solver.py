"""Exact independent checks for solver.py. Python 3.11+, no packages."""
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations, permutations, product
import json
from math import lcm
from pathlib import Path
from random import Random
import subprocess
import sys
from tempfile import TemporaryDirectory

import solver

ROOT = Path(__file__).resolve().parent


def check(test, message):
    if not test:
        raise ArithmeticError(message)


def rejection(action, reason):
    try:
        action()
    except (TypeError, ValueError, KeyError, ZeroDivisionError):
        return
    raise ArithmeticError("expected rejection: " + reason)


def cycles(n):
    for size in range(2, n+1):
        for names in combinations(range(n), size):
            pair = tuple(sorted(set(range(n)) - set(names)))
            for tail in permutations(names[1:]):
                cycle = (names[0],) + tail
                yield tuple(zip(cycle, cycle[1:] + cycle[:1])), pair


def reference(q, t, obj):
    """Full cycle enumeration, all cap rows, and dual checks even off-support."""
    n = len(q)
    edges = [(i, j) for i, j in permutations(range(n), 2) if q[i][j]]
    pairs = list(combinations(range(n), 2))
    e, p = len(edges), len(pairs)
    index = {edge: i for i, edge in enumerate(edges)}
    columns, objective = [], []
    y, c = obj["y"], obj["c"]
    for route, omitted in cycles(n):
        bound = c[omitted[0]][omitted[1]] if len(omitted) == 2 else 0
        check(sum(y[i][j] for i, j in route) <= bound, ("dual", route))
        if any(edge not in index for edge in route):
            continue
        col = [0]*(e+p)
        for edge in route:
            col[index[edge]] = 1
        if len(omitted) == 2:
            col[e+pairs.index(omitted)] = 1
        columns.append(col)
        objective.append(0)
    for j in range(p):
        for sign in (1, -1):
            col = [0]*(e+p)
            col[e+j] = sign
            columns.append(col)
            objective.append(int(sign < 0))
    vals = [q[i][j] for i, j in edges] + [t[i][j] for i, j in pairs]
    scale = lcm(*(x.denominator for x in vals))
    A = [list(row) for row in zip(*columns)]
    b = [int(v*scale) for v in vals]
    x, dual, _ = solver.prior("recursive-transfer", "flow5").optimize(A, b, objective)
    check(all(v >= 0 for v in x.values()), "negative reference variable")
    for row, rhs in zip(A, b):
        check(sum(row[j]*v for j, v in x.items()) == rhs, "reference row")
    for col, cost in zip(columns, objective):
        check(sum(z*price for z, price in zip(col, dual)) <= cost, "reference dual")
    answer = sum(objective[j]*v for j, v in x.items()) / Q(scale)
    check(sum(z*price for z, price in zip(b, dual)) == answer*scale,
          "reference gap")
    check(answer == obj["D"], "column generation differs from full master")
    return answer


def four_way(values):
    q, t = solver.zeros(6), solver.zeros(6)
    for a, b in [(0, 2), (2, 1), (0, 3), (3, 1), (1, 4),
                 (4, 0), (1, 5), (5, 0), (0, 1), (1, 0)]:
        q[a][b] = Q(1)
    for weight, (a, b) in zip(values, product((2, 3), (4, 5))):
        t[a][b] = t[b][a] = Q(weight)
    return q, t


def examples():
    stats = {}
    default = solver.solve(solver.example(), stats=stats)
    check(default["D"] == 0 and stats["columns"] > stats["initial"],
          "thirds example needed more columns")
    check(reference(default["table"], default["budget"], default) == 0,
          "default")
    for n in (5, 6):
        q = solver.zeros(n)
        q[0][1] = q[1][0] = Q(2, 7)
        for table in (solver.zeros(n), q):
            obj = solver.solve(table)
            check(reference(table, obj["budget"], obj) == 0, "empty or two-cycle")
    for weights in ((0,)*4, (Q(1, 4),)*4, (1, 0, 0, 0), (0, 7, 0, 0),
                    (Q(1, 7), Q(1, 3), 0, 0), (0, 0, Q(2, 3), Q(1, 12))):
        q, t = four_way(weights)
        obj = solver.solve(q, t)
        check(reference(q, t, obj) == max(0, 1-sum(weights)), "four-way conflict")
    print("Default, empty, two-cycle, and four-way budgets: 11 checks OK.")


def sampled():
    rnd = Random(123488)
    total = positive = 0
    for n, count in ((5, 28), (6, 20), (7, 8)):
        for turn in range(count):
            q, t = solver.zeros(n), solver.zeros(n)
            for j in range(1+rnd.randrange(1, 6)):
                length = n-2 if j == 0 else rnd.randint(2, n)
                route = rnd.sample(range(n), length)
                w = Q(rnd.randint(1, 7), rnd.randint(1, 5))
                for a, b in zip(route, route[1:] + route[:1]):
                    q[a][b] += w
            if turn % 3:
                for a, b in combinations(range(n), 2):
                    t[a][b] = t[b][a] = Q(rnd.randrange(4), rnd.randint(1, 7))
            if n <= 6 and turn % 9 == 0:
                for a, b in permutations(range(n), 2):
                    q[a][b] += Q(1, 97)
            obj = solver.solve(q, t)
            exact = reference(q, t, obj)
            replay = json.loads(json.dumps(obj, default=str))
            check(solver.verify(replay) == exact, "in-memory replay")
            total += 1
            positive += int(exact > 0)
    check(0 < positive < total, "need both positive and zero objectives")
    print(f"{total} seeded exact full-master checks n=5..7; {positive} positive D.")


def cli():
    q, t = four_way([Q(1, 7), Q(1, 3), 0, 0])
    (ROOT / "tmp/solver").mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=ROOT / "tmp/solver") as temp:
        def save(name, obj):
            path = Path(temp) / name
            path.write_text(json.dumps(obj, default=str), encoding="utf-8-sig")
            return path

        base = [sys.executable, "-B", str(ROOT / "solver.py")]
        data = subprocess.check_output(base + ["--table", save("q.json", q),
                                               "--budget", save("caps.json", t)])
        obj = json.loads(data)
        check(obj["D"] == "11/21", "file inputs")
        log = subprocess.check_output(base + ["--verify", save("cert.json", obj)],
                                      text=True)
        check(log.strip().endswith("11/21"), "file replay")
        default = json.loads(subprocess.check_output(base))
        check(solver.verify(default) == 0, "CLI default")
    print("CLI exact files and certificate replay OK.")


def adversarial():
    q, t = four_way([Q(1, 7), Q(1, 3), 0, 0])
    obj = solver.solve(q, t)
    # Verify must not obtain any LP or decomposition routine.
    original = solver.prior
    try:
        solver.prior = None
        check(solver.verify(obj) == Q(11, 21), "independent check")
    finally:
        solver.prior = original
    for key in ("D", "X", "feasible", "cycle", "weight", "price", "y"):
        bad = deepcopy(obj)
        if key == "D":
            bad["D"] += 1
        elif key == "X":
            bad["X"][2][4] += 1
            bad["X"][4][2] += 1
        elif key == "feasible":
            bad[key] = True
        elif key == "cycle":
            seq = bad["cycles"][0]["cycle"]
            seq[0] = seq[1]
        elif key == "weight":
            bad["cycles"][0]["weight"] *= 2
        elif key == "price":
            bad["c"][0][1] = bad["c"][1][0] = 2
        elif key == "y":
            # This preserves the dual objective but violates a free two-cycle.
            bad["y"][2][3] = bad["y"][3][2] = 1
        rejection(lambda: solver.verify(bad), key)
    rejection(lambda: solver.solve([[0]*4 for _ in range(4)]), "n too small")
    for value in (0.5, False, -1, 2, "1/0"):
        bad = deepcopy(q)
        bad[0][1] = value
        rejection(lambda: solver.solve(bad), "invalid flow")
    t[0][1] = 1
    rejection(lambda: solver.solve(q, t), "asymmetric budget")
    print("Bad inputs and 7 altered certificates rejected, including off-support dual.")


if __name__ == "__main__":
    examples()
    sampled()
    cli()
    adversarial()
