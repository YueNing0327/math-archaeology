"""Independent checks of a concrete integer lower bound and the ten-term obstruction."""
from pathlib import Path
from fractions import Fraction
from collections import Counter
import json
import sys
ROOT=Path(__file__).resolve().parent
UP=ROOT.parent/"halfupper"
sys.path.insert(0,str(UP))
import verify as upper


def require(ok):
    if not ok:raise ValueError("certificate failed")


def check_terms():
    seed=json.loads((UP/"root.json").read_bytes())
    upper.verify(seed)
    r=upper.box(seed["radius"])
    require(seed["names"][-4:]==["u","v","w","z"])
    u,v,w,z=[upper.box(x)+upper.I(-r.h,r.h) for x in seed["center"][-4:]]
    h=(u+1).sqrt()-u.sqrt()-1
    i=(v+2).sqrt()+v.sqrt()-2*(v+1).sqrt()
    j=(z+1).sqrt()-z.sqrt()+w.sqrt()-(w+1).sqrt()
    alpha=-(i*(w-z)+j)/(h-i*u)
    beta=w-z-u*alpha
    require(alpha.l>0 and beta.l>0)
    terms=[alpha*(u+1).sqrt(), -alpha*u.sqrt(), -alpha,
           beta*(v+2).sqrt(), beta*v.sqrt(), -2*beta*(v+1).sqrt(),
           (z+1).sqrt(), -z.sqrt(), w.sqrt(), -(w+1).sqrt()]
    total=sum(terms)
    require(total.l<=0<=total.h)
    bounds=[]
    for mask in range(1,2**len(terms)-1):
        s=sum(x for k,x in enumerate(terms) if (mask>>k)&1)
        gap=max(s.l,-s.h)
        require(gap*100000>145*upper.D)
        bounds.append((gap,mask))
    gap,idx=min(bounds)
    return dict(relative_rows=[alpha.report(),beta.report(),1],
                terms=[x.report() for x in terms],subsets=len(bounds),
                minimum_abs_lower=upper.decimal(gap),lower_minimizer_mask=idx,
                mask_bit0_is_term=1)


def factors(hist):
    roots=Counter();logs=Counter()
    for x,w in hist.items():
        if not x:continue
        y=x;u=1;v=1
        for p in (2,3,5,7,11,13,17,19,23):
            a=0
            while y%p==0:y//=p;a+=1
            if a:
                logs[p]+=a*w*x
                u*=p**(a//2)
                if a%2:v*=p
        require(y==1 and u*u*v==x)
        roots[v]+=u*w
    return sum(x*w for x,w in hist.items()),sum(x*x*w for x,w in hist.items()),sorted(roots.items()),sorted(logs.items())


def example():
    obj=json.loads((ROOT/"example.json").read_bytes())
    k=obj["input_bits"];t=obj["step"]
    require(type(k)is int and k>0 and type(t)is int and t>0)
    left=Counter();right=Counter()
    A=B=0
    for x,y,w in obj["blocks"]:
        require(all(type(z)is int for z in (x,y,w)) and min(x,y)>=0 and w>0)
        a,b,c,d=x,y+t,x+t,y
        # Flip both columns on odd-parity prefixes. Opposite parities cancel on deleting any input bit.
        require(c-a==b-d==t and a+b==c+d)
        left[a]+=w;left[b]+=w;right[c]+=w;right[d]+=w
        A+=w*max(a,b);B+=w*max(c,d)
    require(sum(left.values())==sum(right.values())==2<<k)
    la,lb=factors(left),factors(right)
    require(la==lb)
    N,E,roots,logs=la
    gap=Fraction(B-A,N)
    require(gap>Fraction(14173347518,10**11) and max(max(left),max(right))<=5*t)
    return dict(input_bits=k,blocks=len(obj["blocks"]),step=t,total=N,hits=[A,B],
                max_cell_over_step=str(Fraction(max(max(left),max(right)),t)),
                square_sum=E,root_groups=len(roots),log_groups=len(logs),
                gap=str(gap),lower_truncated_15=(gap.numerator*10**15)//gap.denominator)


if __name__=="__main__":
    print(json.dumps(dict(no_hit=check_terms(),example=example()),indent=2))
