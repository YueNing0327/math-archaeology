"""Compress a signed witness on [1,2] to <=8 locations (Python 3.10+).

Input: UTF-8 CSV with columns x,h,c and optional error. Use decimal or
rational literals, one row per location. Positive norm budget --radius
defaults to 1. A zero c is ignored. The sign of each retained c is fixed.
"""
import argparse
import csv
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, factorial, isqrt
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from compress_witness import compress, null_direction, round_masses
from verify_correlation import require

ANCHORS = (2, 15, 34, 53, 73, 94, 113, 126)
N, SCALE = 34, 10**45
ERROR = Q(1, 10**39)
FAC = [factorial(i) for i in range(N+1)]
require(Q(N*N, SCALE)+4*Q(N+2, (N+1)*factorial(N+1)) < ERROR)
WINDOWS = json.loads((HERE / "eight_windows.json").read_text(encoding="utf-8"))
EPS = Q(96000001, 10**11)
SCORE_SLACK = Q(5,10**20)
require((SCORE_SLACK-Q(1,10**27))**2 > 2*ERROR)


@lru_cache(maxsize=32768)
def gram_floor(x, y):
    """Return SCALE times a lower bound for a single Gram entry."""
    width = 4*(x.denominator*y.denominator)**2
    a, b = x.numerator*y.denominator, y.numerator*x.denominator
    return sum((width*SCALE)//((width+(n*a-m*b)**2)*FAC[n]*FAC[m])
               for n in range(1,N+1) for m in range(1,N+1))


def moments(points):
    return [[gram_floor(x, 1+Q(k,128)) for x in points] for k in ANCHORS]


def root_above(q):
    require(q >= 0)
    r = 10**27
    return Q(1 + isqrt(q.numerator*r*r//q.denominator), r)


def score(points, signs, scores, radius, p):
    """Downward certificate after normalization, measurement errors included."""
    require(sum(p.values())==1 and min(p.values())>=0)
    y = sum(w*scores[i] for i,w in p.items())
    g = sum((1 if i==j else 2)*w*v*signs[i]*signs[j]*gram_floor(points[i],points[j])
            for i,w in p.items() for j,v in p.items() if i<=j) / SCALE
    return y-radius*root_above(g+ERROR)


def split_both(p, ids, direction):
    """Both nonnegative endpoints on a null line, without normalizing."""
    for sign in (1,-1):
        a = [sign*u for u in direction]
        step = min(p[i]/(-v) for i,v in zip(ids,a) if v<0)
        out = {i:p[i]+step*v for i,v in zip(ids,a) if p[i]+step*v>0}
        require(0 < len(out) < len(p))
        yield out


def scalar_at(window, x):
    """Cubic interpolation on the same four knots as the window verifier.
    Common factor 10^11 cancels when normalizing by the observed span.
    """
    left,right,values,_ = window
    t = (x-1)*128
    require(left <= t <= right)
    start = min(max(t//1-1,left),right-3)
    value = Q(0)
    for j in range(start,start+4):
        part = Q(values[j-left])
        for k in range(start,start+4):
            if k!=j:
                part *= (t-k)/(j-k)
        value += part
    return value


def split_ray(points, signs, r):
    ids=list(r)
    lo,hi=min(points[i] for i in ids),max(points[i] for i in ids)
    if hi-lo <= Q(48,128):
        # One affine equation for mass, seven signed moments for polynomials.
        a = [[Q(1)]*len(ids)] + [[signs[i]*points[i]**k for i in ids] for k in range(7)]
        yield from split_both(r,ids,null_direction(a))
    else:
        for win in WINDOWS:
            if win[0] <= (lo-1)*128 and (hi-1)*128 <= win[1]:
                y={i:scalar_at(win,points[i]) for i in ids}
                low,high = min(y.values()),max(y.values())
                if low==high:
                    continue
                for side in [low,high]:
                    part={i:r[i]*abs(y[i]-side)/(high-low) for i in ids if y[i]!=side}
                    require(1<=len(part)<=8)
                    yield part


def short_candidates(points, signs, rows, p):
    if len(p)<=8:
        yield "basic",p
        return
    ids=list(p)
    z=null_direction([[row[i] for i in ids] for row in rows])
    if min(z)<0<max(z):
        for group in split_both(p,ids,z):
            yield "mixed",group
        return
    z=[abs(v) for v in z]
    step=min(p[i]/a for i,a in zip(ids,z) if a>0)
    r={i:step*a for i,a in zip(ids,z) if a}
    rest={i:p[i]-r.get(i,0) for i in ids if p[i]>r.get(i,0)}
    if rest:
        yield "remainder",rest
    if len(r)<=8:
        yield "ray",r
    else:
        for group in split_ray(points, signs, r):
            kind="local" if max(points[i] for i in r)-min(points[i] for i in r)<=Q(48,128) else "window"
            yield kind,group


def fixed(q, digits=15):
    n=(q*10**digits)//1
    return ("-" if n<0 else "")+str(abs(n)//10**digits)+"."+str(abs(n)%10**digits).zfill(digits)


def solve(records,radius=Q(1),compare=True):
    radius=Q(radius)
    cases=[tuple(map(Q,r)) for r in records if Q(r[2])]
    if not cases or radius<=0:
        raise ValueError("Need nonzero witness and positive radius")
    points,values,coeff,errors=zip(*cases)
    if len(set(points))!=len(points) or min(points)<1 or max(points)>2 or min(errors)<0:
        raise ValueError("Use distinct x in [1,2] and error>=0")
    mass=sum(map(abs,coeff))
    signs=[1 if c>0 else -1 for c in coeff]
    scores=[s*y-e for s,y,e in zip(signs,values,errors)]
    weights=[abs(c)/mass for c in coeff]
    rows=[[s*t for s,t in zip(signs,row)] for row in moments(points)]
    p=compress(weights,rows,scores)
    den=10**12*ceil(2+max(map(abs,scores))/radius)
    best=None
    for name,z in short_candidates(points,signs,rows,p):
        norm=sum(z.values())
        nums=round_masses({i:w/norm for i,w in z.items()},den)
        rounded={i:Q(val,den) for i,val in nums.items()}
        y=score(points,signs,scores,radius,rounded)
        if best is None or y>best[0]:
            best=(y,name,nums)
    require(best is not None)
    y,name,nums=best
    require(len(nums)<=8 and sum(nums.values())==den)
    print(f"input {len(points)} -> {len(p)} -> {len(nums)}; branch {name}; norm cap {radius}")
    if compare:
        before=score(points,signs,scores,radius,dict(enumerate(weights)))
        require(y>=before+radius*SCORE_SLACK-radius*EPS)
        print("input score >=",fixed(before))
    print("output score >=",fixed(y))
    print("signed weights: (x, numerator), denominator",den)
    print(" ".join(f"({points[i]}, {signs[i]*nums[i]})" for i in sorted(nums)))
    return y,name,[(points[i],values[i],Q(signs[i]*nums[i],den),errors[i]) for i in sorted(nums)]


def demos():
    print("Scores are lower bounds rounded down; pointwise uncertainty included.")
    for label, xs in [
        ("long circuit", [0,8,24,43,63,83,103,120,128]),
        ("short circuit", list(range(0,41,5))),
        ("off grid", [0,9,23,37,48,62,75,90,100])
    ]:
        den=100 if label=="off grid" else 128
        points=[1+Q(i,den) for i in xs]
        c=null_direction(moments(points))
        require(all(c))
        print("\n"+label+": rational null direction, observations +/-0.002, error 0.00001")
        rows=[(x,Q(1 if v>0 else -1,500),v,Q(1,100000)) for x,v in zip(points,c)]
        y,kind,_=solve(rows)
        require(y>Q(1,1000) and kind in ("window","local"))
    print("\n129 regular samples, response affine plus a signed step.")
    rows=[(1+Q(i,128),Q(3*i,640)+Q(1 if i>=64 else -1,20),
           Q(1 if i>=64 else -1),Q(1,100000)) for i in range(129)]
    y,kind,_=solve(rows)
    require(y>Q(1,1000) and kind=="mixed")


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("csv",nargs="?",type=Path)
    ap.add_argument("--radius",type=Q,default=Q(1))
    ap.add_argument("--compare",action="store_true",help="Also score the full input (quadratic cost)")
    args=ap.parse_args()
    if args.csv is None:
        demos()
    else:
        with args.csv.open(encoding="utf-8-sig",newline="") as stream:
            rows=[(r["x"],r["h"],r["c"],r.get("error") or "0") for r in csv.DictReader(stream)]
        solve(rows,args.radius,args.compare)


if __name__=="__main__":
    main()
