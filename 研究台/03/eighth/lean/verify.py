#!/usr/bin/env python3
"""Offline replay of the projection bounds; write no artifacts under Mathlib."""
from pathlib import Path
import argparse, collections, hashlib, json, os, subprocess, tempfile

HERE = Path(__file__).resolve().parent
REV = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
MODULES = ['Eighth', 'Cube', 'Witness', 'Equality', 'SecondMoment', 'Parity', 'Extrema']
AXIOMS = {'Classical.choice', 'propext', 'Quot.sound'}
ENDPOINTS = {
    'sharp','perm_bound','histogram_bound','equality_iff','equal_levels','profile_values',
    'cube_bound','sharp_all','moment_bound','moment_sharp','cube_moment_bound',
    'cube_moment_sharp','histogram_extremum','moment_extremum'
}

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def run(project, tmp):
    cache = project / '.lake' / 'packages'
    mathlib = cache / 'mathlib'
    require((mathlib/'.lake/build/lib/lean/Mathlib.olean').is_file(), 'missing compiled Mathlib')
    env = os.environ.copy()
    env['ELAN_TOOLCHAIN'] = 'leanprover/lean4:v4.36.0'
    env['LEAN_PATH'] = os.pathsep.join(map(str,[tmp]+sorted(cache.glob('*/.lake/build/lib/lean'))))
    calls = []
    def command(label, args):
        print(label,flush=True)
        p = subprocess.run(list(map(str,args)), cwd=tmp, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, encoding='utf-8', errors='replace')
        require(not p.returncode, label+'\n'+p.stdout[-4800:])
        calls.append({'label':label, 'returncode':p.returncode})
        return p.stdout
    rev = command('Mathlib revision', ['git','-C',mathlib,'rev-parse','HEAD']).strip()
    require(rev==REV, 'unexpected Mathlib revision '+rev)
    version = command('Lean version', ['lean','--version']).strip()
    require('version 4.36.0,' in version, version)
    def digests():
        return {n+'.lean':hashlib.sha256((HERE/(n+'.lean')).read_bytes()).hexdigest()
                for n in MODULES+['Audit']}
    sha = digests()
    base = ['lean','-j2','--tstack=131072','-R',HERE,
            '-DautoImplicit=false','-DrelaxedAutoImplicit=false']
    for m in MODULES:
        out=tmp/(m+'.olean')
        text=command('compile '+m,base+['-o',out,HERE/(m+'.lean')])
        require(out.exists() and not text.strip(), 'diagnostics in '+m+'\n'+text)
    log=command('read proof dependencies',base+[HERE/'Audit.lean'])
    lines=[line.split('\t') for line in log.splitlines()]
    require(all(x[0] in ('TOTAL','USED','AXIOMS') for x in lines),log[-2500:])
    entries=[x[1:] for x in lines if x[0]=='AXIOMS']
    require([x[1] for x in lines if x[0]=='TOTAL']==[str(len(entries))],'missing declarations')
    counts=collections.Counter(m for m,n,ax in entries)
    require(set(counts)==set(MODULES),'incomplete coverage')
    names={n for _,n,_ in entries}
    require(all('ProjectionEighth.'+n in names for n in ENDPOINTS),'missing endpoints')
    axioms={a for _,_,s in entries for a in s.split(',') if a}
    require(axioms<=AXIOMS,'unexpected axioms '+str(axioms-AXIOMS))
    edges=[list(edge) for edge in sorted({tuple(x[1:]) for x in lines if x[0]=='USED'})]
    require(len(edges)==36,'unexpected proof edge count: '+str(len(edges)))
    kernels={}
    for m in MODULES:
        out=command('kernel '+m,['leanchecker','-v',m]).splitlines()
        require('replaying '+m in out and
                all(x.startswith('replaying ') and x[10:] in MODULES for x in out),
                'kernel replay mismatch '+str(out[:10]))
        kernels[m]=out
    require(sha==digests(),'Lean input changed during the run')
    return {'passed':True,'lean':version,'mathlib':rev,'sha256':sha,'modules':MODULES,
            'declarations':len(entries),'counts':dict(counts),'axioms':sorted(axioms),
            'endpoints':sorted(ENDPOINTS),'proof_edges':edges,'kernel':kernels,
            'calls':calls,'audit':entries}

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--project',required=True,type=Path,
                        help='Lean project with the pinned .lake/packages cache')
    parser.add_argument('--output',type=Path,help='write a new JSON report')
    parser.add_argument('--compare',type=Path,help='require the same result as this report')
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='eighth-') as td:
        result=run(args.project.resolve(strict=True),Path(td))
    if args.compare:
        require(result==json.loads(args.compare.read_text(encoding='utf-8')),'comparison mismatch')
    if args.output:
        with args.output.open('x', encoding='utf-8', newline='\n') as f:
            json.dump(result,f,ensure_ascii=False,indent=2)
            f.write('\n')
    print('PASS',result['declarations'],'declarations,',len(result['proof_edges']),
          'checked proof edges,',len(result['kernel']),'kernel replays')
