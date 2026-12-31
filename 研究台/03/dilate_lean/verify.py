#!/usr/bin/env python3
"""Offline replay for the finite moment transfer. No imports from the main bound package."""
from pathlib import Path
import argparse, collections, hashlib, json, os, subprocess, tempfile
HERE=Path(__file__).resolve().parent
UP='Conjectures.MolsTen.DeltaEncodingTelescopingIdentity'
PIN='f6a71f16f0bab7e2fb9b14af044f50450665b81e'
HASH='950c0b1121f02d38f115b8f0917eff1107ff1e8e6786403728db3b824465fee0'
REV='fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
MODS=[UP,'Dilate','Transfer','Binary','Supremum']
def require(ok,message):
    if not ok:raise RuntimeError(message)
def replay(project,tmp):
    deps=project/'.lake/packages'
    require((deps/'mathlib/.lake/build/lib/lean/Mathlib.olean').exists(),'missing Mathlib')
    env=os.environ.copy()
    env.update(ELAN_TOOLCHAIN='leanprover/lean4:v4.36.0',
               LEAN_PATH=os.pathsep.join(map(str,[tmp]+sorted(deps.glob('*/.lake/build/lib/lean')))))
    calls=[]
    def run(label,*args):
        print(label,flush=True)
        p=subprocess.run(list(map(str,args)),cwd=tmp,env=env,stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT,encoding='utf-8',errors='replace')
        require(not p.returncode,label+'\n'+p.stdout[-3800:])
        calls.append({'stage':label,'returncode':p.returncode})
        return p.stdout
    files={m:HERE/(m.replace('.','/')+'.lean') for m in [*MODS,'Audit']}
    def digests():return {m:hashlib.sha256(p.read_bytes()).hexdigest() for m,p in files.items()}
    hashes=digests()
    require(hashes[UP]==HASH,'upstream file changed')
    rev=run('Mathlib revision','git','-C',deps/'mathlib','rev-parse','HEAD').strip()
    require(rev==REV,'unexpected Mathlib revision '+rev)
    version=run('Lean version','lean','--version').strip()
    require('version 4.36.0,' in version,version)
    base=['lean','-j2','--tstack=131072','-R',HERE,'-DautoImplicit=false','-DrelaxedAutoImplicit=false']
    for m in MODS:
        out=tmp/(m.replace('.','/')+'.olean')
        out.parent.mkdir(parents=True,exist_ok=True)
        text=run('compile '+m,*base,'-o',out,files[m])
        require(out.exists() and not text.strip(),m+'\n'+text)
    log=run('audit',*base,files['Audit'])
    entries=[s.split('\t') for s in log.splitlines()]
    require(all(t[0] in ('TOTAL','AXIOMS','USED') for t in entries),log[-2000:])
    audit=[t[1:] for t in entries if t[0]=='AXIOMS']
    require([t[1] for t in entries if t[0]=='TOTAL']==[str(len(audit))],'count mismatch')
    counts=collections.Counter(m for m,_,_ in audit)
    require(set(counts)==set(MODS),'missing module')
    axioms={x for _,_,a in audit for x in a.split(',') if x}
    require(axioms<={'Classical.choice','propext','Quot.sound'},repr(axioms))
    edges=[t[1:] for t in entries if t[0]=='USED']
    require(len(edges)==28 and ['MomentLift.telescope',UP] in edges,'missing proof dependency')
    kernels={}
    for m in MODS:
        lines=run('kernel '+m,'leanchecker','-v',m).splitlines()
        require('replaying '+m in lines and
                all(t.startswith('replaying ') and t[10:] in MODS for t in lines),repr(lines[:5]))
        kernels[m]=lines
    require(hashes==digests(),'input files changed')
    return dict(passed=True,lean=version,mathlib=rev,upstream=PIN,sha256=hashes,modules=MODS,
                declarations=len(audit),counts=dict(counts),axioms=sorted(axioms),proof_edges=edges,
                kernel=kernels,calls=calls,audit=audit)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--project',required=True,type=Path)
    ap.add_argument('--compare',type=Path)
    ap.add_argument('--output',type=Path)
    args=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='moment-lift-') as td:
        result=replay(args.project.resolve(strict=True),Path(td))
    if args.compare:
        require(result==json.loads(args.compare.read_text(encoding='utf-8')),'report differs')
    if args.output:
        with args.output.open('x',encoding='utf-8',newline='\n') as f:
            json.dump(result,f,ensure_ascii=False,indent=2)
            f.write('\n')
    print('PASS:',result['declarations'],'declarations, 28 direct proof edges, 5 kernel replays')
