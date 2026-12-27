"""Reproduce the simultaneous split checks (Python 3.11+, standard library)."""
import json
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SCRIPTS = (
    "examples", "verify_transport", "verify_common", "verify_sharp",
    "verify_star", "verify_double_star", "verify_inverse",
    "integer/verify_examples", "integer/verify_full", "integer/verify_augment",
    "integer/verify_holes", "integer/verify_parity", "verify_fast", "verify_integral",
)


def execute(*args):
    return subprocess.check_output(
        [sys.executable, "-B", *args], cwd=ROOT, text=True
    ).strip()


def run(name):
    return name + ".py\n" + execute(name + ".py")


def check(test, detail):
    if not test:
        raise ArithmeticError(detail)


def cli():
    saved = json.loads((ROOT / "fair.json").read_text("utf-8"))
    print(execute("common.py", "--verify", "fair.json"))
    example = json.loads(execute("common.py", "--table", "five.json", "--fair", "--witness"))
    check(example["M"] == "1/2" and example["F"] == "1/4" and example["D"] == "0",
          "fractional default example")
    check(example["table"] == saved["table"] and saved["witness"]["X"] == ["0"]*3+["1/4"]*2,
          "fair witness")
    for index in range(5):
        t = [str(int(index == j)) for j in range(5)]
        for flags in [[], ["--fast"]]:
            obj = json.loads(execute("integral.py", "--table", "core.json", *flags, "--budget", *t))
            check((obj["M"], obj["I"], obj["D_Z"]) == (0, 1, int(index in (0, 2))),
                  "integer CLI examples")
    from common import report
    from integral import solve
    table = [[0]*6 for _ in range(6)]
    for cycle in ("12345", "1346", "56", "1245", "23"):
        for a,b in zip(cycle,cycle[1:]+cycle[:1]):
            table[int(a)-1][int(b)-1] += 1
    obj = solve(table, fast=True)
    check((obj["M"], obj["I"]) == (0,1), "orientation example")
    for cycle, value in [("12346",0),("13246",2)]:
        rest = [row[:] for row in table]
        for a,b in zip(cycle,cycle[1:]+cycle[:1]):
            rest[int(a)-1][int(b)-1] -= 1
        check(report(rest)["M"] == value, "orientation residual")
    for n in range(4, 25):
        X,Y=n-2,n-1
        chain=tuple(range(X))
        cycles=[(0,1,2),(0,3),(1,3),(2,3)] if n==4 else [
            (X,)+chain,(Y,0)+chain[2:],(X,Y),(X,)+chain[1:]]
        graph=[[0]*n for _ in range(n)]
        for cycle in cycles:
            for a,b in zip(cycle,cycle[1:]+cycle[:1]):
                graph[a][b]+=1
        out=solve(graph,fast=True)
        check(out["M"]==0 and out["I"]==1 and out["support"]["omitted"]==[1,2,n-1,n],
              "four-way obstruction")
        if n<=8:
            check(solve(graph)["support"]["omitted"]==[1,2,n-1,n],"subset DP omissions")
    print("Sharp four-way family through n=24 OK.")
    print("Fractional certificate, 10 integer CLI checks and the orientation counterexample OK.")


if __name__ == "__main__":
    cli()
    with ThreadPoolExecutor(max_workers=4) as pool:
        for result in pool.map(run, SCRIPTS):
            print(result, flush=True)
    print(f"PASS: {len(SCRIPTS)} suites and CLI checks.")
