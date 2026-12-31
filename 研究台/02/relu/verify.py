#!/usr/bin/env python3
"""Rebuild in a fresh directory, inspect proof terms and replay eleven Lean modules. No downloads."""
import argparse, collections, hashlib, json, os, subprocess, tempfile
from pathlib import Path
HERE = Path(__file__).resolve().parent
PIN = "f6a71f16f0bab7e2fb9b14af044f50450665b81e"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ORIGINALS = {
  "Conjectures.AiFoundations.ReluConeActive": "9380ea9289d193a14f3306b18d5f6e57732d4fa539d599a6d108f0d1982630a8",
  "Conjectures.AiFoundations.ReluConeInactive": "f1783e36ac6b7beecdabccea32eb359158bb77a6c60a3661a4c41b6671914240",
  "Conjectures.AiFoundations.ReluSortedSectorTransfer": "820076bc4558a7109d138fb13c9a85a1046013b0b5857ef60b26dd9c984712f9",
  "Conjectures.AiFoundations.ReluBiasRemoval": "028fc6d0a0bf2055af4e2af8cf0e4c37255192e394f183b517652e7feb6f8ba7",
  "Conjectures.ReluMaxWidth.BiasRemoval": "15342d7efd82cc9211949b13158b5d7afdae42fa9277f6b09b47af76e6842bda",
  "Conjectures.ReluMaxWidth.FirstLayerQuadratic": "b31edd5bd444e55896cbd69aea43a68dba9337adb2c9a58b04ef1802096bf25a",
  "Conjectures.ReluMaxWidth.SecondLayerLinear": "533b6eb1bf6156dd9f2e1ceaca0a8697c44e02bae3c9659b1ba0ccf8365b4157",
  "Conjectures.ReluMaxWidth.SecondLayerSaturation": "1985394edc4e9fec62da7e2d965e42d5067a1216d587107ccffbc3a4ed38e055"
}
ORDER = [*ORIGINALS,"Asymptotic","Cone","TwoRays"]
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}
EXPECTED = {
    ('Homogeneous.relu_sum', 'Conjectures.AiFoundations.ReluConeActive'),
    ('Homogeneous.relu_sum', 'Conjectures.AiFoundations.ReluConeInactive'),
    ('Homogeneous.sorted_iff', 'Conjectures.AiFoundations.ReluSortedSectorTransfer'),
    ('Homogeneous.old_ai', 'Conjectures.AiFoundations.ReluBiasRemoval'),
    ('Homogeneous.old_width', 'Conjectures.ReluMaxWidth.BiasRemoval'),
    ('Homogeneous.width', 'Conjectures.ReluMaxWidth.FirstLayerQuadratic'),
    ('Homogeneous.width', 'Conjectures.ReluMaxWidth.SecondLayerLinear'),
    ('Homogeneous.width', 'Conjectures.ReluMaxWidth.SecondLayerSaturation'),
    ('Homogeneous.perturbation', 'Homogeneous.activate_bound'),
    ('Homogeneous.perturbation', 'Homogeneous.dot_bound'),
    ('Homogeneous.sandwich', 'Homogeneous.main_scale'),
    ('Homogeneous.sandwich', 'Homogeneous.perturbation'),
    ('Homogeneous.ray_forces', 'Homogeneous.sandwich'),
    ('Homogeneous.linear_failure', 'Homogeneous.sandwich'),
    ('Homogeneous.fits_of_main', 'Homogeneous.perturbation'),
    ('Homogeneous.main_iff_rays', 'Homogeneous.ray_forces'),
    ('Homogeneous.main_iff_rays', 'Homogeneous.rays_of_fits'),
    ('Homogeneous.main_iff_bounded', 'Homogeneous.main_iff_rays'),
    ('Homogeneous.sorted_iff', 'Homogeneous.ray_forces'),
    ('Homogeneous.sorted_width', 'Homogeneous.sorted_iff'),
    ('Homogeneous.sorted_width', 'Homogeneous.width'),
    ('Homogeneous.obstruct', 'Homogeneous.width'),
    ('Homogeneous.obstruct', 'Homogeneous.linear_failure'),
    ('Homogeneous.layer_sum', 'Homogeneous.relu_sum'),
    ('Homogeneous.Cell.lift_sum', 'Homogeneous.layer_sum'),
    ('Homogeneous.Cell.envelope', 'Homogeneous.Cell.lift_sum'),
    ('Homogeneous.Fan.envelope', 'Homogeneous.Cell.envelope'),
    ('Homogeneous.Fan.fit', 'Homogeneous.Fan.envelope'),
    ('Homogeneous.Fan.sorted_width', 'Homogeneous.Fan.envelope'),
    ('Homogeneous.Fan.sorted_width', 'Homogeneous.sorted_width'),
    ('Homogeneous.PairTest.bound', 'Homogeneous.balanced_le'),
    ('Homogeneous.Supports.sound', 'Homogeneous.PairTest.bound'),
    ('Homogeneous.Supports.sound', 'Homogeneous.Cell.lift_sum'),
    ('Homogeneous.box_test', 'Homogeneous.Supports.sound'),
    ('Homogeneous.finite_ray', 'Homogeneous.sandwich'),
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
    ap.add_argument("--compare",type=Path)
    ap.add_argument("--output", type=Path, help="optional NEW report file")
    args=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="relu-") as td:
        result = verify(args.project.resolve(strict=True),Path(td))
    if args.compare:
        saved=json.loads(args.compare.read_bytes())
        for k in ("sha256","mathlib","lean","axioms","counts","proof_edges","kernel"):
            check(json.loads(json.dumps(result[k]))==saved[k],k+" mismatch")
    if args.output:
        with args.output.open("x",encoding="utf-8",newline="\n") as f:
            json.dump(result,f,ensure_ascii=False,indent=2)
            f.write("\n")
    print("PASS:", result["declarations"],"declarations,",len(result["proof_edges"]),
          "direct proof edges,",len(result["kernel"]),"kernel replays.")
if __name__=="__main__":
    main()
