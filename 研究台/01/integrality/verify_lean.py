"""Cold Lean replay in an isolated temporary output directory, using only local mathlib."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
NAMES = ("Conjectures/SampleCompression/MaximumFeasibleTableSupport", "Obstruction", "Fractional", "Sharp", "Orientation")
MATHLIB = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
ORIGINAL_SHA256 = '0562f153aba75109eee5da82576c100e06af218354037f2368f5a8b83cbee5a6'
CHECKED = {
    NAMES[0]: set(),
    'Obstruction': {'arrows_of_local', 'no_comp'},
    'Fractional': {'fixed', 'feasible', 'maximal_separation'},
    'Sharp': {'upper', 'sharp', 'min_width'},
    'Orientation': {'comp_iff_large', 'local_iff_arrows'},
}

def replay(project, out):
    packages = (project/'.lake/packages').resolve()
    leaves = [d/'.lake/build/lib/lean' for d in packages.iterdir() if d.is_dir()]
    if not (packages/'mathlib/.lake/build/lib/lean/Mathlib.olean').is_file():
        raise ValueError("pass --project pointing to a built Lean project with .lake/packages/mathlib")
    manifest = json.loads((project/'lake-manifest.json').read_bytes())
    rev = next(x['rev'] for x in manifest['packages'] if x['name']=='mathlib')
    if rev != MATHLIB:
        raise ValueError('mathlib revision in project manifest differs: '+rev)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[out,*leaves])), ELAN_TOOLCHAIN='leanprover/lean4:v4.36.0')
    def run(*cmd):
        r = subprocess.run(cmd, cwd=ROOT, env=env, encoding='utf-8', errors='replace',
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if r.returncode:
            print(r.stdout, file=sys.stderr)
            raise SystemExit(r.returncode)
        return r.stdout.strip()
    report = {'lean':run('lean','--version'),'mathlib_manifest':rev,'files':[]}
    for mod in NAMES:
        src = ROOT/(mod+'.lean')
        digest = hashlib.sha256(src.read_bytes()).hexdigest()
        if mod == NAMES[0] and digest != ORIGINAL_SHA256:
            raise ValueError('the bundled upstream source differs from the frozen file')
        target = out/(mod+'.olean')
        target.parent.mkdir(parents=True,exist_ok=True)
        log = run('lean','-j2','--tstack=131072','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
                  '-o',str(target),mod+'.lean')
        full = mod.replace('/','.')
        kernel = run('leanchecker','-v',full)
        if ('replaying '+full) not in kernel or 'sorryAx' in log or 'warning:' in log:
            raise ValueError((mod,log,kernel))
        checked = re.findall(r"'DeskSeparation\.(\w+)' depends on axioms: \[([^\]]*)\]",log)
        if {n for n,_ in checked} != CHECKED[mod] or any(
                set(a.split(', ')) - {'propext','Classical.choice','Quot.sound'} for _,a in checked):
            raise ValueError((mod,'axiom check failed',log))
        if hashlib.sha256(src.read_bytes()).hexdigest() != digest:
            raise ValueError('file changed during replay: '+mod)
        report['files'].append({'file':mod+'.lean','sha256':digest,
                                'exit':0,'messages':log,'leanchecker':kernel,'leanchecker_exit':0})
    return report

if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--project',type=Path, required=True)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(dir=ROOT) as folder:
        print(json.dumps(replay(args.project,Path(folder)),ensure_ascii=False,indent=2))
