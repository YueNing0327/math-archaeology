"""Round 24 finite checks. Standalone standard-library Python 3.10+."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
NEW = ('parity_locks','lock_cost')
PREVIOUS = ('tolerance_cost','lattice_error','sign_cost','gluing_examples')


def run(name):
    script = ROOT / (name+'.py')
    reference = script.with_suffix('.txt').read_text(encoding='utf-8-sig').splitlines()
    for flags in [[], ['-OO']]:
        result = subprocess.run([sys.executable, '-I','-B',*flags,'-X','utf8',str(script)],
                                cwd=ROOT, capture_output=True,text=True,encoding='utf8')
        if result.returncode or not reference or reference != result.stdout.splitlines():
            raise RuntimeError((name, flags, result.stderr, result.stdout[-150:]))
    return name, len(reference)



def check_extraction(indices):
    """Check equation (6) for every diagonal via the exact Hilbert Gram inverse."""
    from fractions import Fraction as Q
    size = len(indices)
    rows = [[Q(1,i+j+1) for j in indices]+[Q(i==j) for j in indices]
            for i in indices]
    for i in range(size):
        pivot = rows[i][i]
        if pivot<=0:
            raise ArithmeticError("positive pivot")
        rows[i] = [x/pivot for x in rows[i]]
        for j in range(size):
            if i != j:
                v=rows[j][i]
                rows[j] = [x-v*y for x,y in zip(rows[j],rows[i])]
    for i,k in enumerate(indices):
        rhs = Q(2*k+1)
        for j in indices:
            if j!=k:
                rhs *= Q(k+j+1,k-j)**2
        if rows[i][size+i] != rhs:
            raise ArithmeticError(("inverse diagonal", k, rhs))
    return size


if __name__ == '__main__':
    checked=sum(check_extraction([k for k in range(8) if mask & 1<<k])
                for mask in range(1,256))
    checked+=check_extraction([0]+[2**j for j in range(17)])
    checked+=check_extraction([i for j in (2,4,6,8)
                               for i in range(2**j,2**j+2**(j//2))])
    print("Exact coefficient extraction checks:",checked)
    with ThreadPoolExecutor(max_workers=3) as pool:
        for name, length in pool.map(run, NEW+PREVIOUS):
            print("Matched normal and -OO:",name,length,"lines",flush=True)
    print("Finite checks only; the infinite statements use the analytic proofs.")
