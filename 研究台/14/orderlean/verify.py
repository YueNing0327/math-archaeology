"""Cold Lean replay of the order rigidity theorem. No network calls or data enumeration."""
from __future__ import annotations
import argparse, collections, hashlib, json, os, subprocess, tempfile
from pathlib import Path

HERE=Path(__file__).resolve().parent
MATHLIB="fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ORDER=["OrderScalars","OrderProjection","OrderPanels","OrderShape","OrderTournament",
       "OrderEntropy","OrderCost","OrderLaw","OrderForced","EmpiricalFive",
       "OrderUniform","OrderCanonical"]
ALLOWED={"Classical.choice","propext","Quot.sound"}
PREFIX="OrderRigidity."
ENDS=["Target.upper","Target.equality_iff","Target.projected","Target.three_bits",
      "Target.need_three","Target.forced","Target.unique","Target.fixed_unique",
      "Achiever.pointwise","Achiever.no_ties","Reports.Optimal.conserved","Uniform.attain"]
CHAIN={
    "Target.fixed_unique": "Target.unique Target.same_panels",
    "Target.same_panels": "Reports.Optimal.conserved Reports.Optimal.total_iff",
    "Target.parameters": "Reports.compress RationalEdges.expected Target.cost",
    "Target.cost": "Reports.Optimal.total_iff",
    "Reports.Optimal.total_iff":"Reports.Optimal.cost",
    "Reports.Optimal.conserved":"Reports.Optimal.realizes Table.expected_triple",
    "Reports.Optimal.realizes":"Table.cost_duel Reports.Optimal.axis Reports.Optimal.vote",
    "Table.cost_duel":"Table.edge_sum",
    "Table.expected_triple":"Table.loss_triple",
    "Target.upper":"Budget.geometry Table.upper",
    "Target.equality_iff":"Achiever.match_cells Table.decomposition",
    "Target.projected":"Achiever.per_permutation Reports.compress",
    "Target.three_bits":"Ranked.uniform Ranked.axes Ranked.prior Ranked.joint_edge",
    "Target.need_three":"Ranked.three_required",
    "Target.forced":"Achiever.forced",
    "Target.unique":"Achiever.unique Target.achiever Reports.compress",
    "Achiever.unique":"Achiever.per_permutation Ranked.impossible",
    "Achiever.per_permutation":"Ranked.permutation_prob Table.conditional_constant Achiever.match_cells",
    "Achiever.ranked":"Achiever.match_cells Table.ranked_of_match",
    "Achiever.match_cells":"Table.decomposition Table.row_match Table.row_nonneg",
    "Table.decomposition":"Table.gap_id Geometric.entropy_affine",
    "Table.row_match":"strict_tangent Table.ref_le",
    "Table.ref_le":"Table.unique_source Table.total_ref",
    "Table.total_ref":"Table.total_loss",
    "Table.mean_log":"Profile.rate_info",
    "Budget.geometry":"Budget.bot_pos Budget.mid_pos Budget.sq",
    "Budget.gap_irr":"Budget.nonsquare Budget.rational Budget.sq",
    "Reports.compress":"RationalPanel.compress",
    "RationalPanel.compress":"Table.joint_pull",
    "Ranked.no_shared":"Ranked.joint_order Profile.midIrr RationalPanel.compress",
    "Ranked.axes":"Ranked.no_shared",
    "Ranked.insertions":"Table.partition",
    "Ranked.balanced":"Ranked.insertions Ranked.left_signal Profile.insertion Table.complement",
    "Profile.insertion":"Q.zero_of_product",
    "Ranked.left_signal":"Profile.lose_signal Ranked.loser",
    "Ranked.loser":"Table.conditional_switch",
    "Ranked.winner":"Table.conditional_switch",
    "Ranked.uniform":"Ranked.balanced Ranked.winner Profile.win_signal Profile.pin",
    "Profile.pin":"Q.zero_of_product Profile.outerQ",
    "Ranked.permutation_prob":"Ranked.identify Ranked.uniform",
    "Ranked.impossible":"Ranked.represented",
    "Achiever.pointwise":"Achiever.forced",
    "Achiever.optimal":"Achiever.no_ties Achiever.best_possible",
    "Achiever.no_ties":"Achiever.strict",
    "Uniform.attain":"binary_fields Uniform.rational Uniform.achieved Uniform.recovered Achiever.optimal",
    "Uniform.rational":"Uniform.entries",
    "Uniform.entries":"Uniform.triple Uniform.pair",
    "Uniform.triple":"Ranked.insertions Uniform.relabel_t",
    "Uniform.pair":"Uniform.relabel_r",
}
NEEDED={(a,b) for a,ds in CHAIN.items() for b in ds.split()}
def check(ok,msg):
    if not ok:raise ValueError(msg)
def parse(output):
    rows=[r.split("\t") for r in output.splitlines()]
    check(all(r[0] in ("DECL","USES","TOTAL") for r in rows),"unexpected Lean audit output")
    decls=[r for r in rows if r[0]=="DECL"]
    check([r for r in rows if r[0]=="TOTAL"]==[["TOTAL",str(len(decls))]],"incomplete audit")
    counts=collections.Counter(r[1] for r in decls)
    check(set(counts)==set(ORDER),"incorrect module set")
    axmap={k.removeprefix(PREFIX):sorted(a for a in ax.split(",") if a) for _,_,k,ax in decls}
    check(len(axmap)==len(decls),"repeated declaration")
    used={a for ax in axmap.values() for a in ax}
    check(used<=ALLOWED,"unexpected axioms: "+repr(used-ALLOWED))
    edges={(r[1].removeprefix(PREFIX),r[2].removeprefix(PREFIX)) for r in rows if r[0]=="USES"}
    check(NEEDED<=edges,"missing direct edges: "+repr(NEEDED-edges))
    return dict(declarations=len(decls),counts=dict(counts),axioms=sorted(used),
                endpoints={k:axmap[k] for k in ENDS},direct_edges=sorted([list(e) for e in NEEDED]))
def verify(project,tmp):
    pkgs=project/".lake/packages"
    check((pkgs/"mathlib/.lake/build/lib/lean/Mathlib.olean").is_file(),"missing Mathlib build")
    sources={m:HERE/(m+".lean") for m in [*ORDER,"AuditOrder"]}
    def digests():
        return {m:hashlib.sha256(f.read_bytes()).hexdigest() for m,f in sources.items()}
    frozen=digests()
    env=dict(os.environ,ELAN_TOOLCHAIN="leanprover/lean4:v4.36.0",
             LEAN_PATH=os.pathsep.join(map(str,[tmp,*sorted(pkgs.glob("*/.lake/build/lib/lean"))])))
    calls=[]
    def run(label,*args):
        print(label,flush=True)
        p=subprocess.run(list(map(str,args)),cwd=tmp,env=env,encoding="utf8",errors="replace",
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        check(p.returncode==0,label+" failed\n"+p.stdout[-3000:])
        calls.append([label,p.returncode])
        return p.stdout
    revision=run("mathlib","git","-C",pkgs/"mathlib","rev-parse","HEAD").strip()
    check(revision==MATHLIB,"Mathlib mismatch: "+revision)
    version=run("lean","lean","--version").strip()
    check("version 4.36.0," in version,"unexpected compiler: "+version)
    flags=["-j1","--tstack=131072","-DautoImplicit=false","-DrelaxedAutoImplicit=false","-R",HERE]
    for m in ORDER:
        target=tmp/(m+".olean")
        log=run("compile "+m,"lean",*flags,"-o",target,sources[m])
        check(target.is_file() and not log.strip(),"compiler diagnostics: "+log[-2000:])
    audit=parse(run("inspect","lean",*flags,sources["AuditOrder"]))
    replay={}
    for m in ORDER:
        log=run("kernel "+m,"leanchecker","-v",m).splitlines()
        check(log==["replaying "+m],"unexpected replay transcript: "+repr(log[:5]))
        replay[m]=log
    check(frozen==digests(),"Lean files changed during replay")
    return dict(ok=True,lean=version,mathlib=revision,sha256=frozen,
                **audit,kernel=replay,calls=calls)
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--project",type=Path,required=True,help="built local Lean project with .lake/packages")
    p.add_argument("--output",type=Path,help="optional new receipt path")
    p.add_argument("--compare",type=Path,help="compare against a prior receipt")
    p.add_argument("--work",type=Path,default=HERE.parent/"lab/orderlean",
                   help="parent for isolated build directories")
    a=p.parse_args()
    a.work.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="order-",dir=a.work.resolve()) as d:
        result=verify(a.project.resolve(strict=True),Path(d))
    if a.compare:
        reference=json.loads(a.compare.read_bytes())
        for k in ("ok","mathlib","sha256","counts","declarations","axioms","endpoints","direct_edges","kernel"):
            check(reference[k]==result[k],"reference mismatch: "+k)
    if a.output:
        with a.output.open("x",encoding="utf8",newline="\n") as f:
            json.dump(result,f,ensure_ascii=False,indent=2);f.write("\n")
    print("PASS:",len(result["kernel"]),"kernel replays,",result["declarations"],"declarations,",
          len(result["direct_edges"]),"required proof references.")
if __name__=="__main__":main()
