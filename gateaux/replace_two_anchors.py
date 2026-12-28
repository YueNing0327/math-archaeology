"""Input intervals for the double substitution test. Python 3.10+, PowerShell 7."""
import sys
from pathlib import Path
from fractions import Fraction as Q
import math, struct, subprocess, base64
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
import replace_anchor as one
from replace_anchor import S,ID,X,require
from itertools import combinations

def build():
    data=bytearray()
    def interval(x):
        a,b=x
        lo=math.nextafter(float(Q(a,S)),-math.inf)
        hi=math.nextafter(float(Q(b,S)),math.inf)
        require(Q(lo)<=Q(a,S)<=Q(b,S)<=Q(hi))
        data.extend(struct.pack('<dd',lo,hi))
    for mask in range(512):
        pts=tuple(i for i in ID if mask>>i&1)
        if len(pts)<6:continue
        P,H,E=one.basis(pts)
        for i in pts:
            interval(H[i])
            for j in pts:
                interval(P[i][j])
                if j!=i:interval(E[i][j])
    for i in range(129):
        g=one.ker(i,i)-sum(a*one.ker(i,b)for a,b in zip(one.coeff(i),X))
        interval((0,one.up(one.I(0,g.hi).sqrt())))
    for i in range(128):
        for row in one.controls(i):
            for item in row:interval(item)
    return base64.b64encode(data)

def main():
    require(X==(0,8,24,43,63,84,103,120,128))
    code=r"""
$ErrorActionPreference='Stop'
Add-Type -Path './replace_two_anchors.cs' -CompilerOptions '/optimize+'
[AnchorPairTest]::Run([Convert]::FromBase64String([Console]::In.ReadToEnd()))
"""
    subprocess.run(['pwsh','-NoProfile','-NonInteractive','-Command',code],
                   input=build(),cwd=here,check=True)
if __name__=='__main__':main()
