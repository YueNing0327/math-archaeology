#!/usr/bin/env python3
"""Rebuild in a fresh directory, inspect proof terms and replay ten Lean modules. No downloads."""
from concurrent.futures import ThreadPoolExecutor
import argparse, collections, hashlib, json, os, subprocess, tempfile
from pathlib import Path
HERE = Path(__file__).resolve().parent
PIN = "f6a71f16f0bab7e2fb9b14af044f50450665b81e"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ORIGINALS = {
    "Conjectures.Millennium.ExponentialChebyshevRigidity": "76b9f5567cb90b3012eee12976d2f35b65c3a8e430765e314857031b1b2b7b56",
    "Eighth": "88d019f7b823b2e4441060896a78ecce42379ce038dc6c20af68db2e684149fe",
    "Cube": "7ac1caea09916215b74079757f1033afe7970486c6aef68730cf2558e4f5b34b",
    "Witness": "4684d074871922f2808555f7c482f14846e89942c0e30aac31827f81fc2f16b9",
}
ORDER = ["Conjectures.Millennium.ExponentialChebyshevRigidity","Eighth","Moments","Cube","Generic","Readings","Dense","Single","Witness","Endpoint"]
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}
EXPECTED = {
    ("MomentBridge.chebyshev", "Conjectures.Millennium.ExponentialChebyshevRigidity"),
    ("MomentBridge.signed_sum", "MomentBridge.extend_power"),
    ("MomentBridge.rigid", "MomentBridge.chebyshev"),
    ("MomentBridge.rigid", "MomentBridge.signed_sum"),
    ("MomentBridge.rigid", "MomentBridge.recover_zero"),
    ("MomentBridge.support_rigid", "MomentBridge.rigid"),
    ("MomentBridge.finite_coincidences", "MomentBridge.rigid"),
    ("MomentBridge.countable_bad", "MomentBridge.finite_coincidences"),
    ("MomentBridge.outside", "MomentBridge.countable_bad"),
    ("MomentBridge.single_integer_order", "MomentBridge.generic_histogram"),
    ("MomentBridge.rational_witness", "MomentBridge.equal_length"),
    ("MomentBridge.rational_witness", "MomentBridge.equal_power"),
    ("MomentBridge.rational_witness", "MomentBridge.equal_total"),
    ("MomentBridge.rational_witness", "MomentBridge.unequal"),
    ("MomentBridge.rational_bad", "MomentBridge.single_integer_order"),
    ("MomentBridge.rational_bad", "MomentBridge.rational_witness"),
    ("MomentBridge.inside", "MomentBridge.rational_bad"),
    ("MomentBridge.measured_rigid", "MomentBridge.rigid"),
    ("MomentBridge.add_one", "MomentBridge.measured_rigid"),
    ("MomentBridge.add_one", "MomentBridge.same_total"),
    ("MomentBridge.finite_eighth", "MomentBridge.support_rigid"),
    ("MomentBridge.finite_eighth", "ProjectionEighth.cube_bound"),
    ("MomentBridge.sparse_eighth", "MomentBridge.add_one"),
    ("MomentBridge.sparse_eighth", "ProjectionEighth.cube_bound"),
    ("MomentBridge.integer_histogram", "MomentBridge.single_integer_order"),
    ("MomentBridge.integer_eighth", "MomentBridge.integer_histogram"),
    ("MomentBridge.integer_eighth", "ProjectionEighth.cube_bound"),
    ("MomentBridge.uniform_order", "MomentBridge.countable_bad"),
    ("MomentBridge.uniform_order", "MomentBridge.integer_eighth"),
    ("MomentBridge.natural_seed", "ProjectionEighth.example_hits"),
    ("MomentBridge.natural_seed", "ProjectionEighth.example_faces"),
    ("MomentBridge.natural_seed", "ProjectionEighth.example_cells"),
    ("MomentBridge.natural_seed", "ProjectionEighth.extend_faces"),
    ("MomentBridge.natural_seed", "ProjectionEighth.extend_cells"),
    ("MomentBridge.attains", "MomentBridge.natural_seed"),
    ("MomentBridge.exact_generic", "MomentBridge.attains"),
    ("MomentBridge.exact_generic", "MomentBridge.integer_eighth"),
    ("MomentBridge.exact_infinite", "MomentBridge.attains"),
    ("MomentBridge.exact_infinite", "MomentBridge.finite_eighth"),
}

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
    def compile_one(m):
        out = tmp / (m.replace(".", "/") + ".olean")
        out.parent.mkdir(exist_ok=True, parents=True)
        log = run("compile "+m, ["lean","-j2","--tstack=131072","-DautoImplicit=false",
                  "-DrelaxedAutoImplicit=false","-R",src,"-o",out,files[m]])
        check(out.exists() and not log.strip(), "diagnostic: "+m+"\n"+log)
    with ThreadPoolExecutor(max_workers=2) as pool:
        for batch in [ORDER[:2],ORDER[2:4],ORDER[4:6],ORDER[6:9],ORDER[9:]]:
            list(pool.map(compile_one,batch))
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
    def replay(m):
        lines = run("kernel "+m, ["leanchecker", "-v", m]).splitlines()
        check("replaying "+m in lines and all(s.startswith("replaying ") and s[10:] in ORDER
            for s in lines), "replay mismatch: "+repr(lines[:4]))
        return lines
    with ThreadPoolExecutor(max_workers=2) as pool:
        replays=dict(zip(ORDER,pool.map(replay,ORDER)))
    calls.sort(key=lambda r:r["stage"])
    check(digests=={m:sha(p) for m,p in files.items()}, "inputs changed")
    return {"passed": True, "upstream":PIN, "mathlib":rev, "lean":version, "sha256":digests,
            "declarations":len(entries), "counts":dict(modules), "axioms":sorted(axs),
            "proof_edges":sorted(used), "kernel":replays, "calls":calls, "audit":cells}

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--project", type=Path, required=True, help="Lean project with pinned .lake/packages")
    ap.add_argument("--output", type=Path, help="optional NEW report file")
    ap.add_argument("--compare",type=Path,help="compare to an existing report")
    args=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="moments-") as td:
        result = verify(args.project.resolve(strict=True),Path(td))
    if args.compare:
        saved=json.loads(args.compare.read_bytes())
        check(json.dumps(saved,sort_keys=True,allow_nan=False) ==
              json.dumps(result,sort_keys=True,allow_nan=False), "verification report differs")
    if args.output:
        with args.output.open("x",encoding="utf-8",newline="\n") as f:
            json.dump(result,f,ensure_ascii=False,indent=2)
            f.write("\n")
    print("PASS:", result["declarations"],"declarations,",len(result["proof_edges"]),
          "direct proof edges,",len(result["kernel"]),"kernel replays.")
if __name__=="__main__":
    main()
