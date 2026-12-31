"""All finite moment orders: explicit linear key width and quadratic amplitude.
The script uses integer sums; even a hundred moments need no expanded cube.
"""
from __future__ import annotations
from math import comb,lcm
from pathlib import Path
import json, sys

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from verify import require,verify


def certificate(d):
    require(type(d) is int and d>=5,"d must be at least 5")
    n=d-4
    seed=json.loads((ROOT/"examples.json").read_bytes())["four_ten_types"]
    verify(seed)
    t=seed["step"]
    counts={(x,y):w for x,y,w in seed["records"]}
    for e in [(2,0),(4,2),(6,4),(0,6)]:
        counts[e]-=45
    seed=[(x,y,w) for (x,y),w in counts.items() if w]
    require(t==2 and len(seed)==9 and all(abs(x-y)>=t and w>0 for x,y,w in seed),"base")
    M=sum(w*(x+y+t) for x,y,w in seed)
    R=sum(w for x,y,w in seed)
    G=sum(w*(max(x+t,y)-max(x,y+t)) for x,y,w in seed)
    require((M,R,G)==(2600,332,336),"base counts")
    require(80*401*comb(400,200)**2 < 51*16**200,"central binomial estimate")
    H=16**n*4**4*lcm(*range(1,2*n+2))**8
    scales=[(1,H)]
    for j in range(1,n+1):
        a=4*j*j
        numer=(-1)**j*2*(2*n+1)*comb(2*n,n)*comb(2*n,n-j)*H
        den=16**n*(a-1)*a**4
        c,rem=divmod(numer,den)
        require(rem==0 and c!=0,"denominator")
        scales.append((a,c))
    for k in range(5,d+1):
        require(sum(c*a**k for a,c in scales)==0,"moment multiplier")
    count=R*sum(abs(c)*a for a,c in scales)
    width=(count-1).bit_length()
    filler=(1<<width)-count
    require(filler%4==0 and width<=36*n+33,"padding")
    mass=M*sum(abs(c)*a*a for a,c in scales)+8*filler
    gain=G*sum(c*a for a,c in scales)+filler
    require((8*gain-mass)*50000>1437*H,"strict excess")
    require(10000000*gain>1250006*mass,"padded margin")
    q=10**15*gain//mass
    return dict(d=d,scales=len(scales),matches_high_moments=d-4,
                input_bits=width,bit_limit=36*n+33,max_cell_over_step=100*n*n,
                mass_bits=mass.bit_length(),gap_lower_numerator=q,gap_lower_denominator=10**15)


if __name__=="__main__":
    args=[int(x) for x in sys.argv[1:]] or [5,6,10,100]
    print(json.dumps([certificate(d) for d in args],indent=2))
