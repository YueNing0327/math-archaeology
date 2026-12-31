#!/usr/bin/env python3
"""Three costs of improving a list when a group key is already visible.

All targets are numbers of hits, possibly in expectation. The table lists positive
multiplicities per group. Pure Python 3.10+. SPDX-License-Identifier: Apache-2.0
"""
from __future__ import annotations
from collections import Counter,defaultdict
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import argparse
import json
import sys

HERE=Path(__file__).resolve().parent
sys.dont_write_bytecode=True
sys.path.insert(0,str(HERE.parent/"frontier"))
import frontier


def need(ok,msg):
    if not ok:
        raise ValueError(msg)


def natural(x,minval=0):
    return type(x) is int and x>=minval


def normalized(groups):
    need(isinstance(groups,(tuple,list)) and groups,"need nonempty groups")
    for row in groups:
        need(isinstance(row,(tuple,list)) and row and all(natural(n,1) for n in row),
             "each group must list the positive integer counts of its supported labels")
    return [tuple(sorted(row,reverse=True)) for row in groups]


def blocks(row,m):
    return tuple(sum(row[i:i+m]) for i in range(0,len(row),m))


def fixed(batches,T):
    lo,hi=1,max(map(len,batches))
    def score(k):
        return sum(sum(bs[:k]) for bs in batches)
    while lo<hi:
        k=(lo+hi)//2
        if score(k)>=T:
            hi=k
        else:
            lo=k+1
    return dict(keys=lo,bits=(lo-1).bit_length(),hits=score(lo),previous=score(lo-1))


def partition(bs,t):
    """Most concentrated message law with at least t successes in this group."""
    n=sum(bs)
    need(bs[0]<=t<=n,"entropy target outside the active range")
    msg=[n-t+bs[0]]
    todo=t-bs[0]
    for b in bs[1:]:
        if not todo:
            break
        msg.append(min(todo,b))
        todo-=msg[-1]
    return tuple(msg)


def power_product(ns):
    p=1
    for n in ns:
        p*=n**n
    return p


def best_messages(batches,T):
    """Maximize the exact integer product. At most one row needs a partial block."""
    totals=[sum(bs) for bs in batches]
    if T==sum(totals):
        return totals,list(batches)
    if T==sum(bs[0] for bs in batches):
        return [bs[0] for bs in batches],[(n,) for n in totals]
    if len(batches)==1:
        return [T],[partition(batches[0],T)]
    extra=T-sum(bs[0] for bs in batches)
    # Distinguish one row; all other rows take only cumulative block endpoints.
    opts=[]
    for bs in batches:
        sofar=0
        candidates=[]
        for b in bs:
            sofar+=b
            if sofar-bs[0]>extra:
                break
            candidates.append((sofar-bs[0],power_product(partition(bs,sofar))))
        opts.append(candidates)

    @lru_cache(maxsize=None)
    def partly(idx,x):
        return power_product(partition(batches[idx],x+batches[idx][0]))

    def append(layer,items):
        dest={}
        for used,(product,old) in layer.items():
            for diff,benefit in items:
                new=used+diff
                if new>extra:
                    break
                score=product*benefit
                if new not in dest or score>dest[new][0]:
                    dest[new]=score,old+(diff,)
        return dest

    start={0:(1,())}
    before=[start]
    for items in opts[:-1]:
        before.append(append(before[-1],items))
    after=start
    best=-1
    winners=None
    for i in reversed(range(len(batches))):
        limit=totals[i]-batches[i][0]
        if limit:
            for a,(p,v) in before[i].items():
                for b,(q,w) in after.items():
                    left=extra-a-b
                    if not 0<=left<=limit:
                        continue
                    f=p*q*partly(i,left)
                    if f>best:
                        best=f
                        winners=v+(left,)+w[::-1]
        if i:
            after=append(after,opts[i])
    need(winners is not None,"no integral distribution of hits")
    targets=[bs[0]+diff for bs,diff in zip(batches,winners)]
    result=[partition(bs,t) for bs,t in zip(batches,targets)]
    need(sum(targets)==T and power_product(n for row in result for n in row)==best,"entropy dynamic program")
    return targets,result


@lru_cache(maxsize=4096)
def log_mantissa(x,p):
    """Fixed-point bounds on 2*atanh((x-1)/(x+1)) for 1<=x<=2, in units of 2^-p."""
    need(1<=x<=2,"mantissa")
    r=(x-1)/(x+1)
    if not r:
        return 0,0
    n,d=r.numerator,r.denominator
    i,j=n,d
    total=0
    for k in range(p//3+3):
        total+=(i<<(p+1))//((2*k+1)*j)
        i,j=i*n*n,j*d*d
    # Remaining tail <= 2*(1/3)^(2k+3)/(1-1/9) < 2^-p.
    return total,total+k+2


@lru_cache(maxsize=16384)
def log_bounds(x,p):
    """Outward-rounded dyadic endpoints for log_2(x), exact arithmetic."""
    need(x>0,"log argument")
    e=x.numerator.bit_length()-x.denominator.bit_length()
    m=x/F(2)**e
    if m<1:
        m*=2
        e-=1
    if m==1:
        return F(e),F(e)
    a,b=log_mantissa(m,p+12)
    c,d=log_mantissa(F(2),p+12)
    scale=1<<p
    return e+F((a*scale)//d,scale),e+F((b*scale+c-1)//c,scale)


def combine(*weighted):
    v=defaultdict(F)
    for weight,expr in weighted:
        for coeff,arg in expr:
            v[F(arg)]+=F(coeff)*weight
    return [[str(c),str(a)] for a,c in sorted(v.items()) if a!=1 and c]


def evaluate(form,p):
    lo,hi=F(0),F(0)
    for coef,arg in form:
        a,b=log_bounds(F(arg),p)
        c=F(coef)
        lo+=c*(a if c>0 else b)
        hi+=c*(b if c>0 else a)
    return lo,hi


def bounds(lower,upper,p):
    step=p+8
    while True:
        a,_=evaluate(lower,step)
        _,b=evaluate(upper,step)
        lo,hi=max(F(0),a),b
        need(lo<=hi,"inconsistent information bounds")
        if (hi-lo)*(1<<p)<=1:
            return dict(low=float(lo),high=float(hi),enclosure=[str(lo),str(hi)],gap_bound=str(hi-lo),
                        lower_log2=lower,upper_log2=upper)
        step+=12
        need(step<=p+256,"insufficient logarithm precision")


def entropy(batches,T,p):
    targets,parts=best_messages(batches,T)
    N=sum(map(sum,batches))
    expr=combine((F(1),[(F(n,N),F(sum(row),n)) for row in parts for n in row]))
    res=bounds(expr,expr,p)
    return dict(bits=(res['low']+res['high'])/2,
                targets=targets,blocks=[list(row) for row in parts],**res)


def at_slope(hist,m,z):
    """Exact expected successful mass for one group at dual slope log2 z."""
    if sum(k for _,k in hist)<=m:
        return F(sum(r*k for r,k in hist))
    need(z>1,"slope must be positive")
    a,b=z.numerator,z.denominator
    # Scale lambda by a. Changes of the active set occur at b*r and a*r.
    stops=sorted({x for r,_ in hist for x in (r*a,r*b)})
    def sign(u):
        span=(a-b)*u
        return sum(k*min(span,max(0,(a*r-u)*b)) for r,k in hist)-m*span
    left,right=0,len(stops)-1
    while left<right:
        mid=(left+right)//2
        if sign(stops[mid])>0:
            left=mid+1
        else:
            right=mid
    u=stops[left]
    nH=H=NF=Fmass=0
    for r,k in hist:
        if r*b>=u:
            nH+=k
            H+=r*k
        elif r*a>=u:
            NF+=k
            Fmass+=r*k
    if not sign(u):
        return H+F(m-nH)*u/b
    need(left>0 and nH<m and Fmass>0,"no active interval")
    return H+F((m-nH)*a*Fmass,b*NF+(a-b)*(m-nH))


def information(rows,m,T,p):
    """Exact single-row optimum or certified sandwich over all conditional channels."""
    sizes=list(map(sum,rows))
    N=sum(sizes)
    base=[sum(row[:m]) for row in rows]
    hist=[tuple(Counter(row).items()) for row in rows]
    def masses(z):
        return list(map(F,base)) if z==1 else [at_slope(h,m,z) for h in hist]
    def point(z,values):
        expr=[]
        z_out=z
        for row,size,t in zip(rows,sizes,values):
            r=frontier.solve(row,m,F(t,size))
            need(F(r["success"])*size==t,"wrong local success")
            if r["mode"]=="interior":
                if z is None and len(rows)==1:
                    z_out=F(r["z"])
                need(z_out==F(r["z"]),"inconsistent marginal slope")
            elif r["mode"]=="free" and m<len(row):
                need(z is not None and z*row[m]<=row[m-1],"zero-cost slope too large")
            expr.append((F(size,N),r["log2"]))
        return dict(z=None if z_out is None else str(z_out),hits=str(sum(values)),
                    targets=list(map(str,values)),log2=combine(*expr))
    def exact(data):
        return dict(points=[data],mix_high="0",**bounds(data["log2"],data["log2"],p))
    if T==sum(base):
        return exact(point(F(1),base))
    if T==N:
        return exact(point(None,sizes))
    if len(rows)==1:
        return exact(point(None,[T]))
    a,b=F(1),F(2)
    va,vb=masses(a),masses(b)
    while sum(vb)<T:
        a,va=b,vb
        b*=2
        vb=masses(b)
    if sum(vb)==T:
        return exact(point(b,vb))
    # Slope difference in bits <= 2*(b-a)/a since ln 2 > 1/2.
    while (b-a)*(1<<(p+3))>a:
        z=(a+b)/2
        vz=masses(z)
        s=sum(vz)
        if s==T:
            return exact(point(z,vz))
        if s<T:
            a,va=z,vz
        else:
            b,vb=z,vz
    t0,t1=sum(va),sum(vb)
    need(t0<T<t1,"failed to enclose target")
    A,B=point(a,va),point(b,vb)
    w=(T-t0)/(t1-t0)
    lower=combine((F(1),A["log2"]),(F(T-t0,N),[(1,a)]))
    upper=combine((1-w,A["log2"]),(w,B["log2"]))
    return dict(points=[A,B],mix_high=str(w),**bounds(lower,upper,p))


def solve(groups,width,goal,precision=32):
    rows=normalized(groups)
    N=sum(map(sum,rows))
    need(natural(width,1) and natural(goal) and goal<=N and natural(precision,1),"width, goal or precision")
    bs=[blocks(row,width) for row in rows]
    baseline=sum(v[0] for v in bs)
    T=max(goal,baseline)
    f=fixed(bs,T)
    h=entropy(bs,T,precision)
    info=information(rows,width,T,precision)
    need(F(info["enclosure"][0])<=F(h["enclosure"][1]) and F(h["enclosure"][0])<=f["bits"],
         "inconsistent ordering of costs")
    return dict(total=N,baseline=baseline,width=width,goal=goal,achieved=T,precision=precision,
                fixed=f,entropy=h,information=info)


def read_groups(doc):
    """Allow complete clipped-energy/list curves in lieu of explicitly named labels."""
    need(isinstance(doc,dict),"expected a JSON object")
    need(sum(k in doc for k in ("groups","curves","fibers"))==1,"choose groups or complete curves/fibers")
    if "groups" in doc:
        return normalized(doc["groups"])
    sys.path.insert(0,str(HERE.parent/"interface"))
    from curves import fiber
    curves=doc.get("curves",doc.get("fibers"))
    need(isinstance(curves,list) and curves and all(isinstance(row,dict) for row in curves),"empty curves")
    if "fibers" in doc:
        keys=[json.dumps(c["key"],sort_keys=True) for c in curves if "key" in c]
        need(not keys or len(keys)==len(set(keys))==len(curves),"missing or duplicate fiber key")
        curves=[{k:v for k,v in row.items() if k in ("mass","energy","capacity")} for row in curves]
    output=normalized([[weight for weight,count in fiber(c)["histogram"] for _ in range(count)] for c in curves])
    if "mass" in doc:
        need(natural(doc["mass"],1) and sum(map(sum,output))==doc["mass"],"inconsistent mass")
    return output


def read_csv(path,keys,label,weight=None):
    sys.path.insert(0,str(HERE.parent/"interface"))
    from interface import read_table
    table=read_table(path,keys,label,weight)[0]
    return normalized([list(table[key].values()) for key in sorted(table)])


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    group=cli.add_mutually_exclusive_group(required=True)
    group.add_argument("--input",type=Path,help="JSON with groups or complete curves")
    group.add_argument("--csv",type=Path,help="UTF-8 table, use with --keys and --target")
    cli.add_argument("--keys",nargs="+")
    cli.add_argument("--target")
    cli.add_argument("--weight")
    cli.add_argument("--width",type=int,required=True)
    cli.add_argument("--hits",type=int,required=True)
    cli.add_argument("--precision",type=int,default=32)
    cli.add_argument("-o","--out",type=Path)
    a=cli.parse_args()
    if a.csv:
        if not a.keys or not a.target:
            cli.error("CSV needs --keys and --target")
        groups=read_csv(a.csv,a.keys,a.target,a.weight)
    else:
        if a.keys or a.target or a.weight:
            cli.error("CSV options need --csv")
        groups=read_groups(json.loads(a.input.read_bytes()))
    result=solve(groups,a.width,a.hits,a.precision)
    raw=json.dumps(result,indent=2)+"\n"
    if a.out:
        with a.out.open("x",encoding="utf8",newline="\n") as stream:
            stream.write(raw)
    else:
        print(raw,end="")


if __name__=="__main__":
    try:
        main()
    except (ValueError,KeyError,OSError,ArithmeticError,TypeError) as e:
        sys.exit("ledger: "+str(e))
