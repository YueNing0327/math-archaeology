"""Inverse audit for integer binary arrays; no learning or sampling. Python 3.10+."""
from __future__ import annotations
import argparse, json, math
from fractions import Fraction
from pathlib import Path
from itertools import accumulate

def checked(b,why):
    if not b:raise ValueError(why)

def nat(x):return type(x)==int and x>=0

def idxpairs(n,j):
    bit=1<<(n-1-j)
    for x in range(1<<n):
        if not (x & bit):yield x,x|bit

def size(v):
    n=len(v).bit_length()-1
    checked(1<=n<=20 and (1<<n)==len(v) and all(map(nat,v)) and sum(v)>0,'expected a nonempty integral table of size 2^d, 1<=d<=20')
    return n

def marginals(v):
    n=size(v)
    return [[v[a]+v[b] for a,b in idxpairs(n,j)] for j in range(n)]

def hits(v,j):
    return sum(max(v[a],v[b]) for a,b in idxpairs(size(v),j))

def witness(n=3,scale=1,offset=0):
    checked(type(n)==int and 3<=n<=20 and nat(scale) and scale and nat(offset),'invalid example')
    left=[];right=[]
    for i in range(1<<(n-1)):
        a=(i+1)%4;b=i%4
        for z in (0,1):
            odd=(i.bit_count()+z)%2
            left.append(offset+scale*(b+1 if odd else a))
            right.append(offset+scale*(b if odd else a+1))
    return left,right

def affine(m):
    checked(type(m)==list and 1<=len(m)<=20,'one marginal for each omitted bit needed')
    n=len(m)
    checked(all(type(v)==list and len(v)==(1<<(n-1)) and all(map(nat,v)) for v in m),'bad marginal')
    checked(sum(m[0])>0,'zero mass')
    # For a word x choose its least significant 1. Delete that bit and read its marginal.
    c=[0]
    for x in range(1,1<<n):
        k=(x&-x).bit_length()-1
        ii=((x>>(k+1))<<k)+(x&((1<<k)-1))
        c.append(m[n-1-k][ii]-c[x^(1<<k)])
    for j in range(n):
        checked(all(c[a]+c[b]==s for (a,b),s in zip(idxpairs(n,j),m[j])),'incompatible marginals')
    sign=[1 if x.bit_count()%2==0 else -1 for x in range(len(c))]
    lo=max(-x for x,u in zip(c,sign) if u>0)
    hi=min(x for x,u in zip(c,sign) if u<0)
    checked(lo<=hi,'no nonnegative completion')
    return c,sign,lo,hi

def audit(marginals, histogram=None, energy=None, target=None):
    """Marginals indexed by omitted coordinate from left. Histogram includes zero cells."""
    m=marginals;n=len(m)
    j=n-1 if target is None else target
    checked(nat(j) and j<n,'target must be a zero-based coordinate')
    c,s,L,U=affine(m)
    N=sum(c);K=len(c)
    def at(t):return [x+u*t for x,u in zip(c,s)]
    def score(t):return hits(at(t),j)
    # The number of completions may dwarf the size of the input.
    # The L1 objective has breakpoints at these doubled coordinates.
    cuts=sorted((c[b]-c[a])*s[a] for a,b in idxpairs(n,j))
    y=cuts[len(cuts)//2]//2
    candidates={max(L,min(U,x)) for x in (y,y+1)}
    low=min(candidates,key=lambda x:(score(x),x))
    high=max((L,U),key=lambda x:(score(x),-x))
    out=dict(bits=n,mass=N,target=j,zero_word_range=[L,U],count=U-L+1,
             unrestricted=dict(min_hits=score(low),argmin=low,max_hits=score(high),argmax=high))
    if histogram is not None:
        checked(type(histogram)==list and len(histogram)==K and all(map(nat,histogram)) and sum(histogram)==N,'bad histogram: supply all sorted cell counts including zero')
        histogram=sorted(histogram)
        E=sum(i*i for i in histogram)
        checked(energy is None or energy==E,'energy contradicts histogram')
        energy=E
    if energy is None:return out
    checked(nat(energy),'bad second moment')
    q=sum(x*u for x,u in zip(c,s))
    disc=q*q-K*(sum(x*x for x in c)-energy)
    checked(disc>=0 and math.isqrt(disc)**2==disc,'no integral energy root')
    root=math.isqrt(disc)
    possible=[]
    for a in sorted({-q-root,-q+root}):
        t,r=divmod(a,K)
        if r or not L<=t<=U:continue
        v=at(t)
        if histogram is not None and sorted(v)!=histogram:continue
        possible.append(dict(zero_word=t,table=v,hits=score(t),accuracy=str(Fraction(score(t),N))))
    checked(possible,'no compatible table')
    gap=abs(possible[-1]['hits']-possible[0]['hits'])
    out.update(energy=energy,mode='histogram' if histogram is not None else 'energy',
               compatible=possible,accuracy_gap=str(Fraction(gap,N)))
    if histogram is not None:
        checked(8*gap<=N,'internal inequality failed')
        out.update(eighth_slack=N-8*gap,attains_eighth=8*gap==N)
    return out

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('input',nargs='?',type=Path);p.add_argument('--example',type=int,default=3)
    p.add_argument('--scale',type=int,default=1);p.add_argument('--offset',type=int,default=0)
    p.add_argument('--target',type=int)
    a=p.parse_args()
    try:
        if a.input:doc=json.loads(a.input.read_bytes())
        else:
            x,_=witness(a.example,a.scale,a.offset)
            doc=dict(marginals=marginals(x),histogram=sorted(x))
        if a.target is not None:doc['target']=a.target
        print(json.dumps(audit(**doc),indent=2))
    except (ValueError,TypeError,OSError) as e:p.error(str(e))
if __name__=='__main__':main()
