"""Independent integer checks of small cube witnesses. Python 3.10+, no solver."""
from __future__ import annotations
from collections import Counter
from fractions import Fraction
from itertools import chain
from math import prod
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent

def require(ok, message):
    if not ok:
        raise ValueError(message)

def assemble(sample):
    t=sample["step"]
    require(type(t) is int and t>0,"step")
    left=[];right=[]
    for x,y,count in sample["records"]:
        require(all(type(z) is int and z>=0 for z in (x,y,count)) and count,"invalid row")
        for i in range(len(left),len(left)+count):
            odd=i.bit_count()&1
            left.append((y+t,x) if odd else (x,y+t))
            right.append((y,x+t) if odd else (x+t,y))
    require(len(left).bit_count()==1,"number of input keys is not a power of two")
    return left,right

def log_certificate(hist):
    # For each small cell v in the histogram, collect the factor exponents
    # of v^(v*frequency). No logarithms are evaluated.
    powers=Counter()
    for v,k in hist.items():
        base=v; p=2
        while base>1:
            while base%p==0:
                powers[p]+=k*v
                base//=p
            p+=1
    return sorted(powers.items())

def verify(sample):
    d=sample["order"]
    require(type(d) is int and d>=4,"order")
    a,b=assemble(sample)
    bits=len(a).bit_length()-1
    # Subsequent checks use the actual cube entries, not moment transforms.
    A=list(chain.from_iterable(a)); B=list(chain.from_iterable(b))
    for j in range(bits+1):
        bit=1<<j
        require(all(A[i]+A[i|bit]==B[i]+B[i|bit] for i in range(len(A)) if not i&bit),
                f"projection {j}")
    hist_a=Counter(A);hist_b=Counter(B)
    for k in range(1,d+1):
        require(sum(x**k for x in A)==sum(y**k for y in B),f"power {k}")
    next_diff=sum(x**(d+1) for x in B)-sum(x**(d+1) for x in A)
    require(next_diff!=0,"example also matches the next order")
    logs=log_certificate(hist_a)
    require(logs==log_certificate(hist_b),"Shannon identity")
    # Second proof of equal entropy, via two exact integer products.
    def raw_product(counter):
        return prod(v**(v*n) for v,n in counter.items() if v)
    require(raw_product(hist_a)==raw_product(hist_b),"product")
    n=sum(A)
    left=sum(map(max,a));right=sum(map(max,b))
    require(8*(right-left)>n,"gap does not exceed one eighth")
    return dict(order=d,step=sample["step"],row_types=len(sample["records"]),
                input_bits=bits,rows=len(a),checked_projection_cells=(bits+1)*len(a),
                largest_cell=max(A+B),mass=n,hits=[left,right],gap=str(Fraction(right-left,n)),
                excess=8*(right-left)-n,
                power_sums=[sum(x**j for x in A) for j in range(1,d+1)],
                next_power_B_minus_A=next_diff,entropy_prime_exponents=logs,
                direct_product_checked=True)

def main():
    examples=json.loads((ROOT/"examples.json").read_bytes())
    print(json.dumps({name:verify(s) for name,s in examples.items()},indent=2))

if __name__=="__main__":
    main()
