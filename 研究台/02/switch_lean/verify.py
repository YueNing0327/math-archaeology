"""Compile from scratch against a local Mathlib; audit proof edges and replay each kernel."""
from pathlib import Path
import argparse, collections, hashlib, json, os, subprocess, tempfile
ROOT = Path(__file__).resolve().parent
PIN = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
MODULES = ["Word","Split","Switch","Profile","Hidden","Memory","Sharp","Extremal","Realize","Final"]
STANDARD = {'propext','Quot.sound','Classical.choice'}
EDGES = {
    ("WordProbe.glue", "WordProbe.along"),
    ("WordProbe.glue", "WordProbe.together"),
    ("WordProbe.merge_three", "WordProbe.Affine.skew"),
    ("WordProbe.merge_three", "WordProbe.AtMost.minor"),
    ("WordProbe.triple", "WordProbe.merge_three"),
    ("WordProbe.detect", "WordProbe.triple"),
    ("WordProbe.detect", "WordProbe.glue"),
    ("WordProbe.detect", "WordProbe.AtMost.cross"),
    ("WordProbe.detect", "WordProbe.Budget.left"),
    ("WordProbe.detect", "WordProbe.Budget.right"),
    ("WordProbe.costs", "WordProbe.factor"),
    ("WordProbe.detect_rank", "WordProbe.costs"),
    ("WordProbe.detect_rank", "WordProbe.detect"),
    ("WordProbe.Hidden.increment", "WordProbe.Hidden.early_kernel"),
    ("WordProbe.Hidden.increment", "WordProbe.Hidden.rows_le"),
    ("WordProbe.Hidden.profile_bound", "WordProbe.Hidden.increment"),
    ("WordProbe.Hidden.detect", "WordProbe.detect_rank"),
    ("WordProbe.Hidden.detect", "WordProbe.Hidden.profile_bound"),
    ("WordProbe.Hidden.all_words", "WordProbe.Hidden.detect"),
    ("WordProbe.Sharp.costed_pairs", "WordProbe.Sharp.fits_pair"),
    ("WordProbe.Sharp.costed_pairs", "WordProbe.Sharp.Need.prepend"),
    ("WordProbe.Sharp.costed", "WordProbe.Sharp.costed_pairs"),
    ("WordProbe.Sharp.staircase", "WordProbe.Sharp.costed"),
    ("WordProbe.Sharp.staircase", "WordProbe.block_cost"),
    ("WordProbe.Sharp.staircase", "WordProbe.Hidden.detect"),
    ("WordProbe.realize", "WordProbe.running"),
    ("WordProbe.realize_affinely", "WordProbe.hull_affine"),
    ("WordProbe.Sharp.bounded", "WordProbe.Sharp.staircase"),
    ("WordProbe.Sharp.bounded", "WordProbe.Hidden.hull_cost"),
    ("WordProbe.Sharp.exact_model", "WordProbe.Sharp.bounded"),
    ("WordProbe.Sharp.exact_model", "WordProbe.Hidden.detect")
}

def check(q,msg):
    if not q:raise RuntimeError(msg)

def verify(project,temp):
    files = {k:ROOT/(k+'.lean') for k in [*MODULES,'Audit']}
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
    for k in MODULES:
        o=temp/(k+'.olean')
        log=run('compile '+k,'lean','-j2','--tstack=131072','-DautoImplicit=false',
                '-DrelaxedAutoImplicit=false','-R',ROOT,'-o',o,files[k])
        check(o.is_file() and not log.strip(),'unexpected diagnostics:\n'+log[-3000:])
    audit=run('audit','lean','-j2','-R',ROOT,files['Audit'])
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
              s[10:] in MODULES for s in lines),'unexpected replay: '+str(lines[:4]))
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
