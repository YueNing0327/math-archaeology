"""Cold build, kernel replay and inspection of the complete sample-compression tower.
No network or user project writes. Supply a built Lean project with .lake/packages.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import os
import subprocess
import tempfile
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "integrality"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ORIGINAL_SHA256 = "0562f153aba75109eee5da82576c100e06af218354037f2368f5a8b83cbee5a6"
OLD = ["Conjectures.SampleCompression.MaximumFeasibleTableSupport", "Obstruction", "Fractional", "Sharp"]
NEW = ["Lift", "Menu", "Transport", "Dimension", "Prices", "Tower",
       "Balance", "Refund", "BalancedStep", "SharedTower", "Tickets", "Twenty",
       "Schedule", "GameData", "GameBound", "Root", "SharpGame"]
ORDER = OLD+NEW
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CRITICAL = {
    "all_dimensions":["stages", "fractional_min", "min_width", "comp_two", "PI8AProofPI8Reduction.W"],
    "stages":["step", "base"],
    "step":["preserve_vc", "restrict_comp", "carry_menu", "fractional_step", "half_preserved", "expand_card"],
    "fractional_step":["transport_menu", "transport_fixed"],
    "base":["DeskSeparation.feasible", "DeskSeparation.fixed", "DeskSeparation.no_comp", "base_wins", "base_vc"],
    "base_wins":["DeskSeparation.patch_ok"],
    "DeskLift.Spine.next":["balanced_step", "half_balanced", "carry_menu", "restrict_comp"],
    "balanced_step":["balanced_menu", "balanced_anchor"],
    "balanced_menu":["upper_charge", "lower_charge"],
    "lower_charge":["pay_all"],
    "pay_all":["pay_row"],
    "shared_prices":["shared_good", "fractional_min", "min_width"],
    "shared_good":["start_good", "DeskLift.Spine.next"],
    "shared_lower":["lift_guarantee"],
    "shared_upper":["project_guarantee"],
    "DeskLift.Twenty.all_lower":["shared_lower", "DeskLift.Twenty.portable", "DeskLift.Twenty.guarantee"],
    "DeskLift.Twenty.guarantee":["DeskLift.Twenty.nineteen"],
    "DeskLift.Cert.value":["DeskLift.Twenty.all_lower", "DeskLift.Cert.all_upper"],
    "DeskLift.Cert.all_upper":["shared_upper", "DeskLift.Cert.base_bound"],
    "DeskLift.Cert.base_bound":["DeskLift.Cert.success_bound", "DeskLift.Cert.realizable", "DeskLift.Cert.totalCost"],
    "DeskLift.Cert.success_bound":["DeskLift.Cert.miss_four"],
    "DeskLift.Cert.miss_four":["DeskLift.Cert.root", "DeskLift.Cert.initial"],
    "DeskLift.Cert.root":["DeskLift.Cert.complete", "_private.Root.0.DeskLift.Cert.first"],
    "_private.Root.0.DeskLift.Cert.first":["DeskLift.Cert.sound",
        *["_private.Root.0.DeskLift.Cert.branch"+str(i) for i in range(1,6)]],
    "DeskLift.Cert.sound":["DeskLift.Cert.complete", "DeskLift.Cert.fan_sound"],
}
def qualified(s):
    return s if "." in s else "DeskLift."+s
EXPECTED = {(qualified(k),qualified(w)) for k,v in CRITICAL.items() for w in v}

def check(ok, message):
    if not ok:
        raise ValueError(message)

def verify(project, tmp):
    sys.path.insert(0,str(HERE))
    import partition
    schedule = partition.confirm()
    pkgs = project/".lake/packages"
    src = {m: (BASE if m in OLD else HERE)/(m.replace(".","/")+".lean")
           for m in ORDER+["InspectTower"]}
    src["shared/nine.json"]=HERE.parent/"shared/nine.json"
    src["partition.py"]=HERE/"partition.py"
    src["seed.py"]=HERE/"seed.py"
    def digests():
        return {m: hashlib.sha256(p.read_bytes()).hexdigest() for m,p in src.items()}
    frozen = digests()
    check(frozen[OLD[0]] == ORIGINAL_SHA256, "unexpected upstream W source")
    check((pkgs/"mathlib/.lake/build/lib/lean/Mathlib.olean").exists(), "missing Mathlib cache")
    env = dict(os.environ, ELAN_TOOLCHAIN="leanprover/lean4:v4.36.0",
               LEAN_PATH=os.pathsep.join(map(str,[tmp,*sorted(pkgs.glob("*/.lake/build/lib/lean"))])))
    calls=[]
    def run(label,*cmd):
        print(label,flush=True)
        p=subprocess.run(list(map(str,cmd)),cwd=tmp,env=env,stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT,encoding="utf-8",errors="replace")
        check(p.returncode==0,label+"\n"+p.stdout[-4800:])
        calls.append([label,p.returncode])
        return p.stdout.strip()
    rev=run("mathlib","git","-C",pkgs/"mathlib","rev-parse","HEAD")
    check(rev==MATHLIB,"incorrect mathlib revision: "+rev)
    version=run("Lean","lean","--version")
    check("version 4.36.0," in version,"incorrect compiler: "+version)
    for m in ORDER:
        target=tmp/(m.replace(".","/")+".olean")
        target.parent.mkdir(exist_ok=True,parents=True)
        log=run("compile "+m,"lean","-j2","--tstack=131072","-DautoImplicit=false",
                "-DrelaxedAutoImplicit=false","-R",BASE if m in OLD else HERE,"-o",target,src[m])
        check(target.exists() and not any(token in log for token in ("sorryAx","warning:","error:")),
              m+" diagnostics: "+log)
        check(not log or m in OLD, "unexpected output: "+log)
    report = run("inspect","lean","-j2","-R",HERE,src["InspectTower"])
    rows = [line.split("\t") for line in report.splitlines()]
    check(all(r[0] in ("DECL","TOTAL","REF") for r in rows),"unexpected output in audit")
    declarations = [r for r in rows if r[0]=="DECL"]
    counts=Counter(r[1] for r in declarations)
    check(set(counts)==set(ORDER),"missing module in audit")
    check(len({r[2] for r in declarations})==len(declarations),"duplicate declaration")
    check([r for r in rows if r[0]=="TOTAL"]==[["TOTAL",str(len(declarations))]],"incomplete audit")
    axioms={s for _,_,_,ax in declarations for s in ax.split(",") if s}
    check(axioms<=ALLOWED,"unexpected axioms: "+repr(axioms-ALLOWED))
    refs={(p,q) for r,p,q in (row for row in rows if row[0]=="REF")}
    check(EXPECTED<=refs,"missing references: "+repr(EXPECTED-refs))
    kernel={}
    for m in ORDER:
        lines=run("kernel "+m,"leanchecker","-v",m).splitlines()
        check("replaying "+m in lines and all(s.startswith("replaying ") and s[10:] in ORDER
                                              for s in lines), "bad kernel transcript: "+str(lines))
        kernel[m]=lines
    check(frozen==digests(),"sources changed while validating")
    return {"ok":True,"lean":version,"mathlib":rev,"sha256":frozen,
            "declarations":len(declarations),"new_declarations":sum(counts[m] for m in NEW),
            "counts":dict(counts),"axioms":sorted(axioms),"required_edges":sorted(EXPECTED),
            "kernel":kernel,"calls":calls,
            "schedule":schedule,"theorems":[next(r[2:] for r in declarations if r[2]==name)
                for name in ["DeskLift.all_dimensions","DeskLift.shared_prices","DeskLift.Cert.value"]]}
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--project",required=True,type=Path)
    p.add_argument("--output",type=Path,help="optional NEW output path")
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix="desk-lift-") as directory:
        result=verify(a.project.resolve(strict=True), Path(directory))
    if a.output:
        with a.output.open("x",encoding="utf8",newline="\n") as f:
            json.dump(result,f,indent=2,ensure_ascii=False)
            f.write("\n")
    print("PASS:",result["declarations"],"declarations;",len(result["required_edges"]),
          "required direct references;",len(result["kernel"]),"kernel replays.")
if __name__=="__main__":
    main()
