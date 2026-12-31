#!/usr/bin/env python3
"""Rebuild in a fresh directory, inspect proof terms and replay seven Lean modules. No downloads."""
import argparse, collections, hashlib, json, os, subprocess, tempfile
from pathlib import Path
HERE = Path(__file__).resolve().parent
PIN = "f6a71f16f0bab7e2fb9b14af044f50450665b81e"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ORIGINALS = {
    "Conjectures.Liuxiv.PairChart": "f911bbb8cce34ae3ad4e88dc1d7c00f805c0bd765d054f3a9dc834aa1f82059d",
    "Conjectures.LanglandsBridges.DanusPairedNilpotentChart": "fb1d75061e03f116f3c263382ded56ed5c21f8abaa1d88dcac17ace334a3853d",
}
ORDER = [*ORIGINALS, "Chart", "Anchor", "Cuts", "Noisy", "Descent"]
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}
TRACES = [
    ("liuxiv_to_bridges",ORDER[0]),("bridges_to_liuxiv",ORDER[1]),
    ("liuxiv_to_bridges","global_of_unique"),("liuxiv_to_bridges","lands"),
    ("bridges_to_liuxiv","unique_of_global"),
    ("parameter_pair","liuxiv_to_bridges"),("parameter_pair","bridges_to_liuxiv"),
    ("one_entry","parameter_pair"),("one_entry","chart_pair"),
    ("one_entry_iff","one_entry"),("readout_iff_smul","one_entry_iff"),
    ("readout_iff_smul","line_of_det"),("anchor_iff","readout_iff_smul"),
    ("find_cut","readout_iff_smul"),("find_cut","along_zero"),
    ("realize_cut","axes_test"),("exact_threshold","realize_cut"),
    ("exact_threshold","find_cut"),("noisy_exact","confusion"),("noisy_exact","noisy_labels"),
    ("weighted_exact","exact_threshold"),("weighted_exact","realize_cut"),
    ("weighted_exact","read_lift"),("combination_any","anchor_iff"),
    ("combination_any","all_combinations"),("noisy_any","combination_any"),
    ("noisy_any","weighted_exact"),("noisy_any","confusion")
]

def qualify(s):
    return s if s.startswith('Conjectures.') else 'DeskChart.'+s
EXPECTED = {(qualify(x),qualify(y)) for x,y in TRACES}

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
    ap.add_argument('--compare', type=Path, help='require the same receipt as a prior run')
    args=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="chart-") as td:
        result = verify(args.project.resolve(strict=True),Path(td))
    if args.compare:
        check(result==json.loads(args.compare.read_bytes()),'receipt mismatch')
    if args.output:
        with args.output.open("x",encoding="utf-8",newline="\n") as f:
            json.dump(result,f,ensure_ascii=False,indent=2)
            f.write("\n")
    print("PASS:", result["declarations"],"declarations,",len(result["proof_edges"]),
          "direct proof edges,",len(result["kernel"]),"kernel replays.")
if __name__=="__main__":
    main()
