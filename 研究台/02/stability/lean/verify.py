#!/usr/bin/env python3
"""Rebuild in a fresh directory, inspect proof terms and replay three Lean modules. No downloads."""
import argparse, collections, hashlib, json, os, subprocess, tempfile
from pathlib import Path
HERE = Path(__file__).resolve().parent
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ORDER = ['Stability','Adjoint','Peak']
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}
NS = "DeskStability."
EXPECTED = {(NS+a,NS+b) for a,b in [
    ('estimates', 'err_step'),
    ('estimates', 'leak_step'),
    ('two_leaks', 'estimates'),
    ('equal_leaks', 'two_leaks'),
    ('leak_sq', 'two_step'),
    ('leak_sq_rev', 'leak_sq'),
    ('adjoint', 'leak_sq'),
    ('adjoint', 'leak_sq_rev'),
    ('adjoint', 'equal_leaks'),
    ('adjoint', 'contractive'),
    ('symmetric', 'adjoint'),
    ('peak_tie', 'change_formula'),
    ('adjoint_uniform', 'adjoint'),
    ('adjoint_uniform', 'worst_length'),
]}

def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def verify(project, tmp):
    src = HERE
    files = {m: src / (m.replace(".", "/") + ".lean") for m in [*ORDER, "Audit"]}
    digests = {m: sha(p) for m,p in files.items()}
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
    return {"passed": True, "mathlib":rev, "lean":version, "sha256":digests,
            "declarations":len(entries), "counts":dict(modules), "axioms":sorted(axs),
            "proof_edges":sorted(used), "kernel":replays, "calls":calls, "audit":cells}

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--project", type=Path, required=True, help="Lean project with pinned .lake/packages")
    ap.add_argument("--output", type=Path, help="optional NEW report file")
    ap.add_argument("--compare", type=Path, help="verify against a previous JSON report")
    args=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="noise-stability-") as td:
        result = verify(args.project.resolve(strict=True),Path(td))
    if args.compare:
        previous = json.loads(args.compare.read_bytes())
        actual = json.loads(json.dumps(result))
        for key in ("mathlib","sha256","declarations","counts","axioms","proof_edges","audit"):
            check(actual[key]==previous[key], "mismatch: "+key)
    if args.output:
        with args.output.open("x",encoding="utf-8",newline="\n") as f:
            json.dump(result,f,ensure_ascii=False,indent=2)
            f.write("\n")
    print("PASS:", result["declarations"],"declarations,",len(result["proof_edges"]),
          "direct proof edges,",len(result["kernel"]),"kernel replays.")
if __name__=="__main__":
    main()
