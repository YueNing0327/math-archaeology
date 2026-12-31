#!/usr/bin/env python3
"""Rebuild in a fresh directory, inspect proof terms and replay six Lean modules. No downloads."""
import argparse, collections, hashlib, json, os, subprocess, tempfile
from pathlib import Path
HERE = Path(__file__).resolve().parent
PIN = "f6a71f16f0bab7e2fb9b14af044f50450665b81e"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ORIGINALS = {
    "Conjectures.CaccettaHaggkvist.CycleExtraction": "cc04a43e57d4206470908606c0e18ebe775270206474271979abbfc821b822be",
    "Conjectures.FiveFlow.CutDualCurrent": "8e29ff994497da9f33da7859076e41f8071d3df5aa4cabe5507ce0ce34ce0000",
    "Conjectures.FiveFlow.ReachableUnitCurrent": "c65bd245c0afaefd281fa0d8614233273a276ce83183c13c868cf40cac8465ae"
}
ORDER = ['Conjectures.CaccettaHaggkvist.CycleExtraction', 'Conjectures.FiveFlow.CutDualCurrent', 'Conjectures.FiveFlow.ReachableUnitCurrent', 'MarkedCycle', 'Binary', 'Windows']
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}
EXPECTED = {
    ('MarkedCycle.switch_iff_return', 'Conjectures.FiveFlow.CutDualCurrent'),
    ('MarkedCycle.switch_iff_return', 'Conjectures.FiveFlow.ReachableUnitCurrent'),
    ('MarkedCycle.marked', 'MarkedCycle.switch_iff_return'),
    ('MarkedCycle.marked', 'Conjectures.CaccettaHaggkvist.CycleExtraction'),
    ('MarkedCycle.realize', 'MarkedCycle.switch_iff_return'),
    ('MarkedCycle.short_flip_iff', 'MarkedCycle.marked'),
    ('MarkedCycle.short_flip_iff', 'MarkedCycle.realize'),
    ('MarkedCycle.other_iff', 'MarkedCycle.difference'),
    ('MarkedCycle.binary_ring', 'MarkedCycle.short_flip_iff'),
    ('MarkedCycle.binary_ring', 'MarkedCycle.other_iff'),
    ('MarkedCycle.margin_iff', 'MarkedCycle.row_div'),
    ('MarkedCycle.margin_iff', 'MarkedCycle.col_div'),
    ('MarkedCycle.table_iff', 'MarkedCycle.margin_iff'),
    ('MarkedCycle.table_iff', 'MarkedCycle.binary_ring'),
    ('MarkedCycle.flip_rectangle', 'MarkedCycle.table_iff'),
    ('MarkedCycle.four_test', 'MarkedCycle.flip_rectangle'),
    ('MarkedCycle.four_test', 'MarkedCycle.rectangle_of_other')}

def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def verify(project, tmp):
    src = HERE / "lean"
    files = {m: src / (m.replace(".", "/") + ".lean") for m in [*ORDER, "Audit"]}
    digests = {m: sha(p) for m,p in files.items()}
    check(all(digests[m] == h for m,h in ORIGINALS.items()), "upstream Lean bytes changed")
    deps = project / ".lake/packages"
    env = os.environ.copy()
    env["ELAN_TOOLCHAIN"] = "leanprover/lean4:v4.36.0"
    env["LEAN_PATH"] = os.pathsep.join(map(str, [tmp] + sorted(deps.glob("*/.lake/build/lib/lean"))))
    check((deps / "mathlib/.lake/build/lib/lean/Mathlib.olean").exists(), "missing Mathlib cache")
    calls = []
    def run(label, args):
        print(label, flush=True)
        p = subprocess.run(list(map(str,args)), cwd=tmp, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
        check(p.returncode == 0, label+"\n"+p.stdout[-3500:])
        calls.append({"stage":label, "exit":p.returncode})
        return p.stdout
    rev = run("mathlib", ["git", "-C", deps / "mathlib", "rev-parse", "HEAD"]).strip()
    check(rev == MATHLIB, "Mathlib revision differs: "+rev)
    version = run("lean", ["lean","--version"]).strip()
    check("version 4.36.0," in version, "expected Lean 4.36.0")
    for m in ORDER:
        out = tmp / (m.replace(".", "/") + ".olean")
        out.parent.mkdir(exist_ok=True, parents=True)
        log = run("compile "+m, ["lean","-j2","--tstack=131072","-DautoImplicit=false",
                  "-DrelaxedAutoImplicit=false","-R",src,"-o",out,files[m]])
        check(out.exists() and not log.strip(), "diagnostic: "+m+"\n"+log)
    audit = run("audit", ["lean", "-j2", "-R", src, files["Audit"]])
    cells = [line.split("\t") for line in audit.splitlines()]
    check(all(c[0] in ("AXIOMS","TOTAL","USED") for c in cells), "unexpected audit output")
    entries = [r for r in cells if r[0]=="AXIOMS"]
    check([r[1:] for r in cells if r[0]=="TOTAL"] == [[str(len(entries))]], "incomplete audit")
    modules = collections.Counter(r[1] for r in entries)
    check(set(modules)==set(ORDER), "missing module")
    axs = {a for _,_,_,s in entries for a in s.split(",") if a}
    check(axs <= ALLOWED, "unexpected axioms: "+repr(axs-ALLOWED))
    used = {tuple(r[1:]) for r in cells if r[0]=="USED"}
    check(used==EXPECTED, "incomplete proof dependencies")
    replays = {}
    for m in ORDER:
        lines = run("kernel "+m, ["leanchecker", "-v", m]).splitlines()
        check("replaying "+m in lines and all(s.startswith("replaying ") and s[10:] in ORDER
            for s in lines), "replay mismatch: "+repr(lines[:4]))
        replays[m] = lines
    check(digests=={m:sha(p) for m,p in files.items()}, "inputs changed")
    return {"passed": True, "upstream":PIN, "mathlib":rev, "lean":version, "sha256":digests,
            "declarations":len(entries), "counts":dict(modules), "axioms":sorted(axs),
            "proof_edges":sorted(used), "kernel":replays, "calls":calls, "audit":cells}

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--project", type=Path, required=True, help="Lean project with pinned .lake/packages")
    ap.add_argument("--output", type=Path, help="optional NEW report file")
    ap.add_argument("--compare",type=Path)
    args=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="marked-") as td:
        result = verify(args.project.resolve(strict=True),Path(td))
    if args.compare:
        check(json.loads(args.compare.read_bytes())==json.loads(json.dumps(result)), "verification record differs")
    if args.output:
        with args.output.open("x",encoding="utf-8",newline="\n") as f:
            json.dump(result,f,ensure_ascii=False,indent=2)
            f.write("\n")
    print("PASS:", result["declarations"],"declarations,",len(result["proof_edges"]),
          "direct proof edges,",len(result["kernel"]),"kernel replays.")
if __name__=="__main__":
    main()
