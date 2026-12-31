"""Certificate of a pair of finite integer tables. No enumeration of their keys.
Run: python -I -B hundred.py.  Equalities below use only integer arithmetic.
"""
import json
import math
import subprocess
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE / 'seed'))
import verify as seed_verify

def require(ok):
    if not ok:
        raise ArithmeticError("certificate mismatch")

def example(d=100, A=65536, j=2048):
    record = json.loads(subprocess.check_output(
        [sys.executable,'-X','utf8','-I','-B',str(HERE/'seed'/'generate.py'),'--emit',str(j)]))
    seed_verify.verify(record)
    t=int(record['step'],16)
    rows=[tuple(int(v,16) for v in r) for r in record['blocks']]
    S=sum((x+y+t)*m for x,y,m in rows)
    count=sum(m for x,y,m in rows)
    bound=max(max(x,y)+t for x,y,m in rows)
    require(bound==5*t)
    # Each coefficient w(a) means |w| complete copies, with x,y swapped if w<0.
    nodes=[A*i*i for i in range(1,d-1)]
    w={1:F(1)}
    for a in nodes:
        w[a]=-math.prod(F(1-b,a-b) for b in nodes if a!=b)/a**3
    common=math.lcm(*(v.denominator for v in w.values()))
    c={a:int(w[a]*common) for a in w}
    require(all(F(c[a],common)==w[a] for a in w))
    # After telescoping, the multiplier of the unscaled seed's k-th difference.
    residual=[sum(u*a**k for a,u in c.items()) for k in range(3,d+1)]
    require(all(v==0 for v in residual))
    require(sum(u*a**(d+1) for a,u in c.items())!=0)
    require(sum(abs(u)*a*a for a,u in c.items() if a>1)*A<=4*common)
    batch=count*sum(abs(u)*a for a,u in c.items())
    bits=(batch*65536-1).bit_length()
    repeat,pad=divmod(1<<bits,batch)
    require(repeat>=65536 and repeat*batch+pad==1<<bits)
    mass=repeat*S*sum(abs(u)*a*a for a,u in c.items())+pad*t
    # D_a yields a rows with the same clipped difference. Summing these is exact.
    difference=0
    for a,u in c.items():
        contribution=sum(max(-t,min(t,a*(x-y)))*m for x,y,m in rows)
        difference+=repeat*u*a*contribution
    gap=F(difference,mass)
    require(gap>F(1605,10000))
    lo=gap.numerator*10**15//gap.denominator
    return dict(seed_j=j, seed_row_types=len(rows), d=d, A=A,
        zero_multipliers=len(residual),exact_seed_entropy_and_square=True,
        binary_inputs=bits,row_count='2^'+str(bits),batch_repetitions=repeat,
        relative_max_cell=max(c)*bound//t,total_count_bits=mass.bit_length(),
        accuracy_gap_interval=[str(v)+' / 10^15' for v in (lo,lo+1)],
        gap_strictly_above_0_1605=True,
        note='The seed is checked by its cell blocks; higher powers by the exact dilation identity.')
if __name__=='__main__':
    print(json.dumps(example(),indent=2))
