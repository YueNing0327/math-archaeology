"""Seven-point certificate from a signed table with six runs.
Input columns: x,h,c,error (optional, nonnegative). Unit model, d=R=1.
Without arguments run a deterministic 54-row example. Python 3.10+.
"""
import csv
from pathlib import Path
import sys
from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod, ceil
import json

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from compress_eight import (gram_floor, root_above, score, SCALE, ERROR,
                            SCORE_SLACK, fixed, round_masses, require)
from verify_correlation import positive_inverse

M=256
ANCHORS=[1+Q(round(Q(j*M,20)),M) for j in range(21)]
T=Q(903,10**6)
TOL=T+Q(1,10**11)
GRID=json.loads((HERE/"six_run_boxes.json").read_text(encoding="utf8"))


def locate(x,s):
    gaps=[(M*(v-1),M*(w-1)) for v,w,u,z in zip(x,x[1:],s,s[1:]) if u!=z]
    if len(gaps)!=5:
        raise ValueError("Expected exactly six nonempty sign runs in increasing x.")
    rows=[(-1,0,Q(0)),(1,-1,Q(0)),(0,1,Q(256))]
    for j,(l,r) in enumerate(gaps):
        rows.extend([(4-j,j,4*(r+1)),(j-4,-j,4*(1-l))])
    for (u,v,r),(h,k,t) in combinations(rows,2):
        det=u*k-v*h
        if not det:
            continue
        a=(r*k-v*t)/det
        b=(u*t-r*h)/det
        if all(i*a+j*b<=w for i,j,w in rows):
            for block in GRID:
                l,r,d=block[:3]
                if l<=a<=l+d and r<=b<=r+d:
                    return block
            raise ArithmeticError("Missing certificate box")
    raise ValueError("Sign boundaries cannot be matched to a progression within 1/256.")


def orient(x,s,p,observed,den,coef):
    powers=[sum(u*t*(2*v-3)**j/b for u,t,v,b in zip(p,s,x,den)) for j in range(7)]
    c=[sum(t*v for t,v in zip(powers,col)) for col in zip(*coef)]
    mass=sum(map(abs,c))
    require(mass>0)
    c=[v/mass for v in c]
    table=[[Q(gram_floor(a,b),SCALE) for a in ANCHORS] for b in ANCHORS]
    # The dictionary is well conditioned enough for every l1-normalized c.
    inv=positive_inverse([[v-(len(c)*ERROR if i==j else 0) for j,v in enumerate(row)]
                          for i,row in enumerate(table)])
    require(sum(sum(map(abs,row)) for row in inv)<10**14)
    gram=sum(c[i]*c[j]*v for i,row in enumerate(table) for j,v in enumerate(row))
    length=root_above(gram+ERROR)
    require(length>=Q(1,10**7))
    result=[]
    for i,z in enumerate(x):
        val=sum(w*gram_floor(z,a) for w,a in zip(c,ANCHORS))/(length*SCALE)
        result.append(observed[i]-s[i]*Q(val*10**18//1,10**18))
    return result


def reduce_support(x,s,p,observed):
    a,b,d,q,k,h,coef=locate(x,s)
    den=[(1+Q(q,2)*(v-Q(3,2)-Q(h,20))**2)**k for v in x]
    linear=orient(x,s,p,observed,den,coef)
    active=dict(enumerate(p))
    def gain(weights):
        return sum(u*linear[i] for i,u in weights.items())/sum(weights.values())
    start=gain(active)
    while len(active)>7:
        ids=list(active)[:8]
        direction={i:s[i]*den[i]/prod(x[i]-x[j] for j in ids if i!=j) for i in ids}
        require(min(direction.values())<0<max(direction.values()))
        old=gain(active)
        if sum(v*(linear[i]-old) for i,v in direction.items())<0:
            direction={i:-v for i,v in direction.items()}
        step=min(active[i]/(-v) for i,v in direction.items() if v<0)
        for i,v in direction.items():
            active[i]+=step*v
            require(active[i]>=0)
            if active[i]==0:
                del active[i]
    require(gain(active)>=start)
    for j in range(7):
        col=[si*(2*t-3)**j/d for si,t,d in zip(s,x,den)]
        require(sum(p[i]*v for i,v in enumerate(col))==sum(u*col[i] for i,u in active.items()))
    total=sum(active.values())
    return {i:v/total for i,v in active.items()}


def solve(rows):
    rows=sorted(tuple(map(Q,row)) for row in rows if Q(row[2]))
    if not rows:
        raise ValueError("Missing input witness")
    x,y,c,err=zip(*rows)
    require(len(set(x))==len(x) and x[0]>=1 and x[-1]<=2 and min(err)>=0)
    s=[1 if a>0 else -1 for a in c]
    total=sum(map(abs,c))
    p=[abs(a)/total for a in c]
    observed=[si*yi-ei for si,yi,ei in zip(s,y,err)]
    q=reduce_support(x,s,p,observed)
    unit=10**12*ceil(2+max(map(abs,observed)))
    nums=round_masses(q,unit)
    require(len(nums)<=7 and sum(nums.values())==unit)
    before=score(x,s,observed,Q(1),dict(enumerate(p)))
    after=score(x,s,observed,Q(1),{i:Q(n,unit) for i,n in nums.items()})
    require(after>=before+SCORE_SLACK-TOL)
    print(f"{len(p)} positions -> {len(nums)} positions, unit budget, six runs")
    print("input  score >=",fixed(before))
    print("output score >=",fixed(after))
    print("x, signed numerator; common denominator",unit)
    for i,n in nums.items():
        print(x[i],s[i]*n)
    return after


def demo():
    x=[1+Q(2*i+1,108) for i in range(54)]
    s=[(-1)**(i//9) for i in range(54)]
    c=[si*Q(comb(5,i//9),288) for i,si in enumerate(s)]
    projection=[sum(v*gram_floor(t,u) for v,u in zip(c,x))/SCALE for t in x]
    norm=root_above(sum(a*b for a,b in zip(c,projection))+ERROR)
    return [(x[i],Q(round(projection[i]*10**12/norm),10**12)+Q(s[i],1000),c[i],Q(1,100000))
            for i in range(len(x))]


if __name__=="__main__":
    if len(sys.argv)==1:
        require(solve(demo())>Q(984,10**6))
    else:
        with Path(sys.argv[1]).open(encoding="utf-8-sig",newline="") as stream:
            solve([(r["x"],r["h"],r["c"],r.get("error") or "0") for r in csv.DictReader(stream)])
