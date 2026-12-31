#!/usr/bin/env python3
"""Rebuild in a fresh directory, inspect proof terms and replay ten Lean modules. No downloads."""
import argparse, collections, hashlib, json, os, subprocess, tempfile
from pathlib import Path
HERE = Path(__file__).resolve().parent
PIN = "f6a71f16f0bab7e2fb9b14af044f50450665b81e"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ORIGINALS = {
    "Conjectures.GeneralizedRamanujan.HeckeCompressionDefect": "f987aefb09df4a265beffea92d7c022b9a06e2c7878d47061f2b67be1c0ba7b1",
    "Conjectures.Liuxiv.FilteredWordTrace": "a3e907ba50f22d41b7bb7a8ca48742a780c1431aad5062c63c4bf05eadbda809",
}
ORDER = [*ORIGINALS, "Window", "Certificate", "Sharp", "Trace", "BlindChain", "Needle", "Suite", "Gates"]
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}
EXPECTED = {
    ("HiddenReturns.split_identity", "Conjectures.GeneralizedRamanujan.HeckeCompressionDefect"),
    ("HiddenReturns.kill_reach", "HiddenReturns.split_identity"),
    ("HiddenReturns.stop", "HiddenReturns.kill_reach"),
    ("HiddenReturns.stop", "HiddenReturns.full_reach"),
    ("HiddenReturns.window_cap", "HiddenReturns.stop"),
    ("HiddenReturns.window_cap", "HiddenReturns.hidden_stall"),
    ("HiddenReturns.window", "HiddenReturns.window_cap"),
    ("HiddenReturns.necessary", "HiddenReturns.kill_reach"),
    ("HiddenReturns.invariant_iff", "HiddenReturns.necessary"),
    ("HiddenReturns.invariant_iff", "HiddenReturns.sufficient"),
    ("HiddenReturns.no_return", "HiddenReturns.pool_le"),
    ("HiddenReturns.criterion", "HiddenReturns.no_return"),
    ("HiddenReturns.criterion", "HiddenReturns.pool_safe"),
    ("HiddenReturns.criterion", "HiddenReturns.sufficient"),
    ("HiddenReturns.canonical", "HiddenReturns.pool_safe"),
    ("HiddenReturns.canonical", "HiddenReturns.pool_le"),
    ("HiddenReturns.Delay.sharp", "HiddenReturns.Delay.dim"),
    ("HiddenReturns.Delay.sharp", "HiddenReturns.Delay.erased"),
    ("HiddenReturns.Delay.sharp", "HiddenReturns.Delay.positive_zero"),
    ("HiddenReturns.Blocks.blind", "HiddenReturns.Blocks.prefix_trace"),
    ("HiddenReturns.Blocks.same_except", "HiddenReturns.Blocks.blind"),
    ("HiddenReturns.Blocks.reverse_probes", "HiddenReturns.Blocks.same_except"),
    ("HiddenReturns.Blocks.reverse_probes", "HiddenReturns.window"),
    ("HiddenReturns.Blocks.reverse_probes", "HiddenReturns.Blocks.as_op"),
    ("HiddenReturns.BlindChain.sharp", "HiddenReturns.Blocks.blind"),
    ("HiddenReturns.BlindChain.sharp", "HiddenReturns.BlindChain.dim"),
    ("HiddenReturns.BlindChain.sharp", "HiddenReturns.BlindChain.first_and_only"),
    ("HiddenReturns.Needle.timed", "HiddenReturns.Needle.walk"),
    ("HiddenReturns.Needle.exact_word", "HiddenReturns.Needle.timed"),
    ("HiddenReturns.Needle.prescribed", "HiddenReturns.Blocks.blind"),
    ("HiddenReturns.Needle.prescribed", "HiddenReturns.Needle.exact_word"),
    ("HiddenReturns.Needle.prescribed", "HiddenReturns.Blocks.as_op"),
    ("HiddenReturns.Suite.complete_iff", "HiddenReturns.Needle.prescribed"),
    ("HiddenReturns.Suite.complete_iff", "HiddenReturns.window"),
    ("HiddenReturns.Suite.optimal", "HiddenReturns.Suite.size"),
    ("HiddenReturns.Suite.optimal", "HiddenReturns.Suite.least_iff"),
    ("HiddenReturns.Suite.least_iff", "HiddenReturns.Suite.complete_iff"),
    ("HiddenReturns.Blocks.prefix_trace", "Conjectures.Liuxiv.FilteredWordTrace"),
    ("HiddenReturns.Gates.matrix_defect", "Conjectures.GeneralizedRamanujan.HeckeCompressionDefect"),
    ("HiddenReturns.Gates.gram", "HiddenReturns.Gates.matrix_defect"),
    ("HiddenReturns.Gates.adjoint_test", "HiddenReturns.Gates.gram"),
    ("HiddenReturns.Gates.adjoint_test", "HiddenReturns.Gates.no_escape"),
    ("HiddenReturns.Gates.recover", "HiddenReturns.Gates.one_contrast"),
    ("HiddenReturns.Gates.recover", "HiddenReturns.Gates.stationary"),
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
    ap.add_argument("--compare",type=Path,help="compare to an existing report")
    args=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="returns-") as td:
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
