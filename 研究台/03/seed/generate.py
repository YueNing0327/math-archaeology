"""Exact integer examples: common proper marginals, Shannon entropy and energy.

The number of keys is exponential; the output is a run-length encoding.
Use --emit J to print all block types for one instance.  Standard library only.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from decimal import Decimal, localcontext
from fractions import Fraction


def build(j: int):
    if type(j) is not int or j < 8:
        raise ValueError("j must be an integer at least 8")
    n = 5**j
    M = j*n
    t = 3 << (n.bit_length()-1)
    S = E = 0
    rest = n
    correction = []
    while rest:
        position = rest.bit_length()-1
        B = 1 << position
        rest -= B
        S += position*B
        E += rest
        if rest:
            correction.append((rest*(t >> position), 0, 150*B))
    P = 5*S-8*M
    Q = 40*M-11*P-50*E
    R = 5*P-10*M+50*E
    if min(P,Q,R) <= 0 or 6*P+Q+R != 30*M:
        raise ArithmeticError("mixture")
    seed = [(5*(t//3),2*(t//3),9*P), (0,t//4,4*Q), (0,4*t,R)] + correction
    count = sum(c for a,b,c in seed)
    bits = (count*j*j-1).bit_length()
    copies,pad = divmod(1 << bits,count)
    blocks = [(a,b,c*copies) for a,b,c in seed]
    if pad:
        blocks.append((0,0,pad))
    return {"j":j,"input_bits":bits,"step":hex(t),
            "blocks":[[hex(a),hex(b),hex(c)] for a,b,c in blocks]}


def digest(sample):
    return hashlib.sha256(json.dumps(sample,sort_keys=True,separators=(",",":")).encode()).hexdigest()


def summarize(sample):
    t = int(sample["step"],16)
    N = H1 = H2 = 0
    for row in sample["blocks"]:
        a,b,r = (int(y,16) for y in row)
        N += (a+b+t)*r
        H1 += max(a,b+t)*r
        H2 += max(a+t,b)*r
    exact = Fraction(H2-H1,N)
    with localcontext() as ctx:
        ctx.prec = 40
        val = Decimal(exact.numerator)/Decimal(exact.denominator)
        cap = Decimal("1.25").ln()/Decimal(4).ln()
        return {"j":sample["j"],"input_bits":sample["input_bits"],"blocks":len(sample["blocks"]),
                "mass_bit_length":N.bit_length(),"block_sha256":digest(sample),
                "exact_gap_hex":[hex(exact.numerator),hex(exact.denominator)],
                "gap_display":format(val,".16f"),"distance_display":format(cap-val,".16f")}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--emit",type=int,metavar="J",help="all integer block parameters, in hexadecimal")
    p.add_argument("--samples",nargs="+",type=int,metavar="J",default=[8,32,256,2048])
    a = p.parse_args()
    try:
        if a.emit is not None:
            print(json.dumps(build(a.emit),separators=(",",":")))
        else:
            print(json.dumps([summarize(build(j)) for j in a.samples],indent=2))
    except ValueError as e:
        p.error(str(e))


if __name__ == "__main__":
    main()
