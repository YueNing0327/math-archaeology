"""Run all omit-two suites, Python 3.11+, standard library."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SUITES = (
    "verify_active", "verify_forced", "verify_walks", "verify_pricing",
    "verify_solver", "verify_diagnose", "verify_upper", "verify_conflicts",
    "verify_extension", "verify_one_sided", "verify_single", "verify_zero",
    "verify_denominators", "all_rationals --test",
)


def execute(*args):
    return subprocess.check_output([sys.executable,"-B",*args],cwd=ROOT,text=True).strip()


def run(cmd):
    name,*args=cmd.split()
    return cmd+"\n"+execute(name+".py",*args)


def insist(test,context):
    if not test:
        raise ValueError(context)


def examples():
    import solver
    for name in ("face-six","mod-three","six-default"):
        data=solver.read(ROOT/(name+"-proof.json"))
        table=solver.read(ROOT/(name+".json"))
        insist(solver.matrix(data["table"],6,"table")==solver.matrix(table,6,"table"),name)
        if name=="face-six":
            insist(solver.matrix(data["budget"],6,"budget")==solver.matrix(
                   solver.read(ROOT/"face-six-budget.json"),6,"budget"),name)
        print(name,execute("solver.py","--verify",name+"-proof.json"))
    diag=json.loads(execute("diagnose.py","face-six-proof.json","--full"))
    solver.verify(diag)
    insist(len(diag["diagnosis"]["terms"])==3,"diagnostic CLI")
    x=json.loads(execute("single.py","--table","eight.json","--pair","7","8"))
    insist(x["U"]=="2/3" and x["I"]==1 and x["copies"]==3,"eight")
    for flag,value in (([],0),(["--integer"],1)):
        b=json.loads(execute("bipartite.py","--table","mod-three.json",*flag))
        insist(solver.Q(b["value"])==value,"mod-three")
    a=json.loads(execute("all_rationals.py","5","13"))
    insist(a["M"]=="13/5" and a["I"]==3,"rationals")
    print("CLI: diagnosis, separate price, integer and fractional K3,3, rational target OK.")


if __name__=="__main__":
    examples()
    with ThreadPoolExecutor(max_workers=4) as pool:
        for report in pool.map(run,SUITES):
            print(report,flush=True)
    print(f"PASS: {len(SUITES)} suites, bundled inputs and CLI checks.")
