"""Rebuild and replay the entire hierarchy, including the two ticket-budget curves."""
import argparse, hashlib, json, os, re, subprocess, sys, tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from verify import verify, check, ALLOWED, OLD, ORDER, BASE, MATHLIB

def check_curves(project, tmp):
    # tmp is the fresh environment returned by verify() in this same run.
    deps=project/".lake/packages"
    src={m:(BASE if m in OLD else HERE)/(m.replace(".","/")+".lean")
         for m in ORDER+["Lottery","InspectLottery"]}
    def hashes():
        return {k:hashlib.sha256(f.read_bytes()).hexdigest() for k,f in src.items()}
    frozen=hashes()
    check(all((tmp/(m.replace(".","/")+".olean")).is_file() for m in ORDER),
          "incomplete build of imported modules")
    env=dict(os.environ,ELAN_TOOLCHAIN="leanprover/lean4:v4.36.0",
             LEAN_PATH=os.pathsep.join(map(str,[tmp,*sorted(deps.glob("*/.lake/build/lib/lean"))])))
    calls=[]
    def run(label,*args):
        print(label,flush=True)
        p=subprocess.run(list(map(str,args)),cwd=tmp,env=env,encoding="utf-8",errors="replace",
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        check(p.returncode==0, p.stdout[-3200:])
        calls.append([label,0])
        return p.stdout
    check(run("mathlib","git","-C",deps/"mathlib","rev-parse","HEAD").strip()==MATHLIB,"mathlib")
    log=run("compile Lottery","lean","-j2","--tstack=131072","-DautoImplicit=false",
            "-DrelaxedAutoImplicit=false","-R",HERE,"-o",tmp/"Lottery.olean",src["Lottery"])
    names={"equal_curve","real_curve","rigid"}
    printed=re.findall(r"'DeskLift.Lottery\.(\w+)' depends on axioms: \[([^\]]*)\]",log)
    check({k for k,_ in printed}==names and len(log.splitlines())==3 and
          all(set(v.split(", "))<=ALLOWED for _,v in printed),"axiom check: "+log)
    raw=run("inspect Lottery","lean","-j2","-R",HERE,src["InspectLottery"])
    rows=[line.split("\t") for line in raw.splitlines()]
    check(all(r[0] in ("DECL","TOTAL","REF") for r in rows),"unexpected audit output")
    decls=[row for row in rows if row[0]=="DECL"]
    check([r for r in rows if r[0]=="TOTAL"]==[["TOTAL",str(len(decls))]],"audit totals")
    axs={a for _,_,ax in decls for a in ax.split(",") if a}
    check(axs<=ALLOWED,repr(axs-ALLOWED))
    required={
        "equal_curve":["Twenty.all_lower","Cert.all_upper","Lottery.reweight","Lottery.mult_sum"],
        "real_curve":["Twenty.all_lower","Cert.all_upper","Lottery.reweight","Lottery.ticket_cap"],
        "rigid":["Lottery.ticket_cap","Lottery.one_miss","Lottery.fails"],
    }
    edges={("DeskLift.Lottery."+k,"DeskLift."+q) for k,v in required.items() for q in v}
    actual={(r[1],r[2]) for r in rows if r[0]=="REF"}
    check(edges<=actual,repr(edges-actual))
    kernel=run("kernel Lottery","leanchecker","-v","Lottery").splitlines()
    check(kernel==["replaying Lottery"],repr(kernel))
    check(frozen==hashes(),"inputs changed")
    return {"ok":True,"sha256":frozen,"declarations":len(decls),
            "theorems":printed,"axioms":sorted(axs),"required_edges":sorted(edges),
            "kernel":kernel,"calls":calls}

def combine(core,curves):
    check(core["ok"] and curves["ok"],"unsuccessful replay")
    check(all(core["sha256"][m]==curves["sha256"][m] for m in ORDER),"different sources")
    return {"ok":True,"declarations":core["declarations"]+curves["declarations"],
            "new_declarations":core["new_declarations"]+curves["declarations"],
            "required_edges":len(core["required_edges"])+len(curves["required_edges"]),
            "replays":len(core["kernel"])+len(curves["kernel"]),"core":core,"lottery":curves}

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--project",type=Path,required=True)
    ap.add_argument("--output",type=Path,help="optional NEW report path")
    a=ap.parse_args()
    project=a.project.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="desk-all-") as td:
        tmp=Path(td)
        core=verify(project,tmp)
        lottery=check_curves(project,tmp)
        result=combine(core,lottery)
    if a.output:
        with a.output.open("x",encoding="utf8",newline="\n") as f:
            json.dump(result,f,indent=2,ensure_ascii=False)
            f.write("\n")
    print("PASS:",result["declarations"],"declarations;",result["required_edges"],
          "direct references;",result["replays"],"kernel replays.")
if __name__=="__main__":
    main()
