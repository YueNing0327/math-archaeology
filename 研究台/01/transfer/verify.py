"""Cold compilation and kernel replay. Adapted from the capacity bridge harness.
SPDX-License-Identifier: Apache-2.0. No downloads; caches are not written to the project.
"""
import argparse, collections, hashlib, json, os, re, subprocess, tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
PIN='f6a71f16f0bab7e2fb9b14af044f50450665b81e'
MATHLIB='fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
ORIGINALS={
    "Conjectures.MolsTen.SumsetIntegerLowerBound": "e14b2cbac87f029747ee36401d9bfa6b9c17059e97e4bd9c6cf3dcdce90fa8d6",
    "Conjectures.Goldbach.AcantIntsumG2": "5eeafd46b02a9fc7eb55ff8a1fbb4c166d9e7fe31dfff96f93165e814c0cf966",
    "Conjectures.ZeroErrorCodes.ProductIndependentSetCertificate": "66314d2fbc3bca6ab8982c98445acecea3855a803aa75d4646882f828a34a56d",
    "Conjectures.MolsTen.ShannonProductIndependentSetCertificate": "899b255c7ff890eaf857aba61c711ee820af90693c82aad53ea43bcdc078dd6e",
    "Conjectures.Legendre.LiLiuRampFloor": "a50c1ee5fffa7820b82a00476760ee6c3ad4d6ca432151695707657227ea013d",
    "Conjectures.QuadraticPrimes.LiLiuRampFloor": "61ae0446d578e4940699fecae038cbaf34141323c0560155400ae10e8aaff3dd",
}
ORDER=[*ORIGINALS,'Readout']
ALLOWED={'propext','Quot.sound','Classical.choice'}
ns='DeskTransfer.'
EXPECTED={
    (ns+'toMols',ORDER[1]),(ns+'toGoldbach',ORDER[0]),(ns+'toShannon',ORDER[2]),
    (ns+'exact_readout',ORDER[2]),(ns+'additive_readout',ns+'exact_readout'),
    (ns+'additive_readout',ORDER[0])
}
TYPES={
    (ORDER[0],ORDER[1],'true'),(ns+'toMols',ORDER[0],'true'),
    (ns+'toGoldbach',ORDER[1],'true'),(ns+'toShannon',ORDER[3],'true'),
    (ORDER[2],ORDER[3],'false'),(ORDER[4],ORDER[5],'false')
}

def check(ok,msg):
    if not ok:raise ValueError(msg)

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def verify(project,tmp,audit_name='Audit'):
    src=HERE/'lean'
    files={m:src/(m.replace('.','/')+'.lean') for m in [*ORDER,audit_name]}
    hashes={m:digest(p) for m,p in files.items()}
    check(all(hashes[m]==h for m,h in ORIGINALS.items()),'upstream bytes differ')
    for m in ORIGINALS:
        check(re.findall(r'^\s*import (\S+)',files[m].read_text('utf8'),re.M)==['Mathlib'],'imports: '+m)
    deps=project/'.lake/packages'
    check((deps/'mathlib/.lake/build/lib/lean/Mathlib.olean').exists(),'missing mathlib')
    env=os.environ.copy()
    env['ELAN_TOOLCHAIN']='leanprover/lean4:v4.36.0'
    env['LEAN_PATH']=os.pathsep.join(map(str,[tmp]+sorted(deps.glob('*/.lake/build/lib/lean'))))
    calls=[]
    def run(label,cmd):
        print(label,flush=True)
        r=subprocess.run(list(map(str,cmd)),cwd=tmp,env=env,
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8',errors='replace')
        check(r.returncode==0,label+'\n'+r.stdout[-3500:])
        calls.append([label,r.returncode])
        return r.stdout
    rev=run('mathlib',['git','-C',deps/'mathlib','rev-parse','HEAD']).strip()
    check(rev==MATHLIB,'unexpected mathlib '+rev)
    version=run('lean',['lean','--version']).strip()
    check('version 4.36.0,' in version,'unexpected Lean')
    warnings={}
    for m in ORDER:
        out=tmp/(m.replace('.','/')+'.olean')
        out.parent.mkdir(exist_ok=True,parents=True)
        log=run('compile '+m,['lean','-j2','--tstack=131072','-DautoImplicit=false',
                '-DrelaxedAutoImplicit=false','-R',src,'-o',out,files[m]])
        check(out.exists(),'no output '+m)
        if m not in ORIGINALS:check(not log.strip(),'unexpected diagnostics\n'+log)
        warnings[m]=[line.split(': warning: ')[-1] for line in log.splitlines() if ': warning: ' in line]
    audit=run('audit',['lean','-j2','-R',src,files[audit_name]])
    cells=[line.split('\t') for line in audit.splitlines()]
    check(all(r[0] in ('TYPE','AXIOMS','USED','TOTAL') for r in cells),'audit diagnostics\n'+audit[:800])
    entries=[r for r in cells if r[0]=='AXIOMS']
    check([r[1:] for r in cells if r[0]=='TOTAL']==[[str(len(entries))]],'audit incomplete')
    modules=collections.Counter(r[1] for r in entries)
    check(set(modules)==set(ORDER),'module missing')
    axs={a for _,_,_,s in entries for a in s.split(',') if a}
    check(axs<=ALLOWED,'unexpected axioms: '+repr(axs-ALLOWED))
    used={tuple(r[1:]) for r in cells if r[0]=='USED'}
    check(used==EXPECTED,'proof dependencies')
    types={tuple(r[1:]) for r in cells if r[0]=='TYPE'}
    check(types==TYPES,'unexpected type comparison')
    replays={}
    for m in ORDER:
        lines=run('kernel '+m,['leanchecker','-v',m]).splitlines()
        check('replaying '+m in lines and all(s.startswith('replaying ') and s[10:] in ORDER
             for s in lines),'replay mismatch '+repr(lines[:4]))
        replays[m]=lines
    check(hashes=={m:digest(p) for m,p in files.items()},'inputs changed')
    return dict(passed=True,upstream=PIN,mathlib=rev,lean=version,sha256=hashes,
        declarations=len(entries),counts=dict(modules),axioms=sorted(axs),warnings=warnings,
        types=sorted(types),proof_edges=sorted(used),kernel=replays,calls=calls,audit=cells)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--project',type=Path,required=True)
    ap.add_argument('--output',type=Path)
    ap.add_argument('--compare',type=Path)
    a=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='transfer-',dir=HERE) as td:
        result=verify(a.project.resolve(strict=True),Path(td))
    if a.output:
        with a.output.open('x',encoding='utf8',newline='\n') as f:
            json.dump(result,f,ensure_ascii=False,indent=2);f.write('\n')
    if a.compare:
        saved=json.loads(a.compare.read_bytes())
        for k in ('sha256','declarations','counts','types','proof_edges','axioms'):
            check(saved[k]==json.loads(json.dumps(result[k])),k+' mismatch')
    print('PASS:',result['declarations'],'declarations,',len(result['proof_edges']),'proof edges,',
          len(result['types']),'type comparisons,',len(result['kernel']),'kernel replays.')
