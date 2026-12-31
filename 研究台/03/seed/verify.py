"""Check actual cell counts, not the entropy-correction algorithm.

No imports from generate.py. Unknown composite cofactors are treated as
independent symbols: sufficient for exact cancellation, not needed to be prime.
"""
from __future__ import annotations
import argparse
from collections import Counter
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent


def require(test, msg):
    if not test:
        raise ValueError(msg)


def log_bounds(z, terms=32):
    # ln((1+z)/(1-z)) lies between s and s plus a geometric tail.
    s = sum(2*z**k/k for k in range(1,2*terms,2))
    return s, s+2*z**(2*terms+1)/((2*terms+1)*(1-z*z))


def constant():
    x,y = log_bounds(F(1,9))
    a,b = log_bounds(F(1,3))
    return x/(2*b), y/(2*a)


def verify(obj, expected=None):
    t = int(obj["step"],16)
    bits,j = obj["input_bits"],obj["j"]
    require(type(bits) is int and bits > 0 and type(j) is int and j >= 8 and t > 0,"shape")
    symbols = Counter()

    def contribute(v,r):
        # Contribution of r*v*log(v), using no real arithmetic at all.
        if not v:
            return
        weight = r*v
        k = (v & -v).bit_length()-1
        symbols[2] += k*weight
        v >>= k
        for p in (3,5):
            while v % p == 0:
                v //= p
                symbols[p] += weight
        if v != 1:
            symbols[v] += weight

    count = lhs = rhs = win1 = win2 = power = 0
    for row in obj["blocks"]:
        a,b,r = [int(x,16) for x in row]
        require(a>=0 and b>=0 and r>0,"integer cell or count")
        u,v,w,z = a,b+t,a+t,b
        # All even rows change by (+t,-t), all odd rows by (-t,+t);
        # every deletion pairs opposite parity, except output deletion.
        require(w-u==t==v-z and u+v==w+z,"marginal step")
        count += r
        lhs += r*(u+v)
        rhs += r*(w+z)
        win1 += r*max(u,v)
        win2 += r*max(w,z)
        power += r*(u*u+v*v-w*w-z*z)
        contribute(u,r);contribute(v,r)
        contribute(w,-r);contribute(z,-r)
    require(count.bit_length()==bits+1 and count.bit_count()==1,"not a binary cube")
    require(lhs==rhs>0 and power==0,"mass or energy")
    require(all(x==0 for x in symbols.values()),"unmatched entropy symbols")
    gap=F(win2-win1,lhs)
    lo,hi=constant()
    require(0<gap<lo and hi-gap<lo*(F(4,j)+F(1,j*j)),"distance from supremum")
    if expected is not None:
        require(j==expected["j"] and bits==expected["input_bits"],"parameters")
        require(lhs.bit_length()==expected["mass_bit_length"] and len(obj["blocks"])==expected["blocks"],"sizes")
        raw=json.dumps(obj,sort_keys=True,separators=(",",":")).encode()
        require(hashlib.sha256(raw).hexdigest()==expected["block_sha256"],"digest")
        require([gap.numerator,gap.denominator]==[int(x,16) for x in expected["exact_gap_hex"]],"exact fraction")
        tol=F(1,2*10**16)
        require(abs(F(expected["gap_display"])-gap)<=tol,"rounded fraction")
        rem=F(expected["distance_display"])+gap
        require(rem-tol<=lo<=hi<=rem+tol,"rounded distance")
    return dict(j=j,input_bits=bits,blocks=len(obj["blocks"]),mass_bits=lhs.bit_length(),
                entropy_symbols=len(symbols),all_cancelled=True,energy_equal=True,
                gap_approx=float(gap))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--input",type=Path,help="one explicit integer sample from generate.py --emit")
    opt=p.parse_args()
    if opt.input:
        print(json.dumps(verify(json.loads(opt.input.read_bytes())),indent=2))
    else:
        results=[]
        for row in json.loads((HERE/"examples.json").read_bytes()):
            raw=subprocess.check_output([sys.executable,"-I","-B",str(HERE/"generate.py"),"--emit",str(row["j"])])
            results.append(verify(json.loads(raw),row))
        print(json.dumps(results,indent=2))


if __name__=="__main__":
    main()
