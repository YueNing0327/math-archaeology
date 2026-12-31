"""Compile from scratch against a local Mathlib; audit proof edges and replay each kernel."""
from pathlib import Path
import argparse, collections, hashlib, json, os, subprocess, tempfile
ROOT = Path(__file__).resolve().parent
PIN = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
DEPS = ["Word","Split","Switch","Profile","Hidden"]
GRID = ["DiscreteDegree","Tickets","Blocks","Protocol"]
MODULES = ["Prefix","Four","Uniform"]
STANDARD = {'propext','Quot.sound','Classical.choice'}
EDGES = {
    ("FourExtra.sync", "WordProbe.along"),
    ("FourExtra.sync", "WordProbe.together"),
    ("FourExtra.triangular", "FourExtra.sync"),
    ("FourExtra.triangular", "WordProbe.AtMost.cross"),
    ("FourExtra.skew_split", "WordProbe.AtMost.minor"),
    ("FourExtra.skew_split", "WordProbe.Affine.skew"),
    ("FourExtra.peel", "FourExtra.sync"),
    ("FourExtra.thin_performance", "FourExtra.triangular"),
    ("FourExtra.thin_performance", "FourExtra.peel"),
    ("FourExtra.thin_performance", "FourExtra.skew_split"),
    ("FourExtra.thin_performance", "WordProbe.AtMost.cross"),
    ("FourExtra.short", "FourExtra.thin_performance"),
    ("FourExtra.short", "WordProbe.costs"),
    ("FourExtra.short", "WordProbe.Hidden.profile_bound"),
    ("FourExtra.short", "WordProbe.Hidden.detect"),
    ("FourExtra.uniform", "FourExtra.short"),
    ("FourExtra.uniform", "GridProbe.replace_blocks"),
    ("FourExtra.uniform", "GridProbe.affine"),
    ("FourExtra.uniform", "GridProbe.LinearSlots.pure")
}

def check(q,msg):
    if not q:raise RuntimeError(msg)

def verify(project,temp):
    files = {k:ROOT/(k+'.lean') for k in [*MODULES,'FourAudit']}
    files.update({k:ROOT.parent/(k+'.lean') for k in DEPS})
    files.update({k:ROOT.parent/'grid'/(k+'.lean') for k in GRID})
    def hashes():
        return {k:hashlib.sha256(f.read_bytes()).hexdigest() for k,f in files.items()}
    sha=hashes()
    paths=project/'.lake/packages'
    check((paths/'mathlib/.lake/build/lib/lean/Mathlib.olean').is_file(),'no compiled Mathlib')
    env=dict(os.environ,ELAN_TOOLCHAIN='leanprover/lean4:v4.36.0',
             LEAN_PATH=os.pathsep.join(map(str,[temp,*sorted(paths.glob('*/.lake/build/lib/lean'))])))
    calls=[]
    def run(stage,*args):
        print(stage,flush=True)
        p=subprocess.run(list(map(str,args)),cwd=temp,env=env,stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT,encoding='utf8',errors='replace')
        check(p.returncode==0,stage+' failed:\n'+p.stdout[-4000:])
        calls.append(dict(stage=stage,exit=p.returncode))
        return p.stdout
    version=run('lean','lean','--version').strip()
    revision=run('mathlib','git','-C',paths/'mathlib','rev-parse','HEAD').strip()
    check('version 4.36.0,' in version,'wrong Lean')
    check(revision==PIN,'wrong Mathlib')
    for k in [*DEPS,*GRID,*MODULES]:
        o=temp/(k+'.olean')
        log=run('compile '+k,'lean','-j2','--tstack=131072','-DautoImplicit=false',
                '-DrelaxedAutoImplicit=false','-R',files[k].parent,'-o',o,files[k])
        check(o.is_file() and not log.strip(),'unexpected diagnostics:\n'+log[-3000:])
    audit=run('audit','lean','-j2','-R',ROOT,files['FourAudit'])
    rows=[s.split('\t') for s in audit.splitlines()]
    check(all(r[0] in {'AXIOMS','USED','TOTAL'} for r in rows),'invalid audit output')
    ax=[r for r in rows if r[0]=='AXIOMS']
    check([r[1:] for r in rows if r[0]=='TOTAL']==[[str(len(ax))]],'incomplete audit')
    counts=collections.Counter(r[1] for r in ax)
    check(set(counts)==set(MODULES),'missing audited module')
    axioms={a for _,_,_,s in ax for a in s.split(',') if a}
    check(axioms<=STANDARD,'extra axioms: '+repr(axioms-STANDARD))
    used={tuple(r[1:]) for r in rows if r[0]=='USED'}
    check(used==EDGES,'direct dependencies differ')
    replays={}
    for k in MODULES:
        lines=run('kernel '+k,'leanchecker','-v',k).splitlines()
        check('replaying '+k in lines and all(s.startswith('replaying ') and
              s[10:] in MODULES+DEPS+GRID for s in lines),'unexpected replay: '+str(lines[:4]))
        replays[k]=lines
    check(sha==hashes(),'sources changed during replay')
    return dict(passed=True,lean=version,mathlib=revision,sha256=sha,declarations=len(ax),
                counts=counts,axioms=sorted(axioms),proof_edges=sorted(used),kernel=replays,
                calls=calls,audit=rows)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--project',type=Path,required=True)
    ap.add_argument('--output',type=Path)
    ap.add_argument('--compare',type=Path)
    args=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='switch-proof-') as folder:
        result=verify(args.project.resolve(strict=True),Path(folder))
    if args.output:
        with args.output.open('x',encoding='utf8',newline='\n') as f:
            json.dump(result,f,indent=2,ensure_ascii=False)
            f.write('\n')
    if args.compare:
        prior=json.loads(args.compare.read_bytes())
        for key in ('sha256','counts','declarations','proof_edges','axioms','passed','mathlib'):
            check(prior[key]==json.loads(json.dumps(result[key])),key+' mismatch')
        check(set(prior['kernel'])==set(result['kernel']),'replay mismatch')
    print('PASS',result['declarations'],'declarations,',len(result['proof_edges']),
          'direct theorem edges,',len(result['kernel']),'kernel replays')

if __name__=='__main__':main()
