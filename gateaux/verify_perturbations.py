"""Round 23 finite checks. Standalone standard-library Python 3.10+."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
NEW = ('tolerance_cost','lattice_error','sparse_flips')
PREVIOUS = ('periodic_sign_angles','sign_cost','gluing_examples')


def run(name):
    script = ROOT / (name+'.py')
    reference = script.with_suffix('.txt').read_text(encoding='utf-8-sig').splitlines()
    for flags in [[], ['-OO']]:
        result = subprocess.run([sys.executable, '-I','-B',*flags,'-X','utf8',str(script)],
                                cwd=ROOT, capture_output=True,text=True,encoding='utf8')
        if result.returncode or not reference or reference != result.stdout.splitlines():
            raise RuntimeError((name, flags, result.stderr, result.stdout[-150:]))
    return name, len(reference)


if __name__ == '__main__':
    with ThreadPoolExecutor(max_workers=3) as pool:
        for name, length in pool.map(run, NEW+PREVIOUS):
            print("Matched normal and -OO:",name,length,"lines",flush=True)
    print("Finite checks only; the infinite statements use the analytic proofs.")
