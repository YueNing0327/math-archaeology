"""Finite, integer-only counting certificate for the rational branch at n=100,000,000."""
from math import isqrt, prod
from collections import Counter
import json

def must(ok):
    if not ok:raise ArithmeticError('counting certificate failed')

def pi_table(n):
    b=isqrt(n)
    xs=[n//i for i in range(1,b+1)]+list(range(n//b-1,0,-1))
    # count 2..x not struck out by the smaller sieve primes
    count={x:x-1 for x in xs}
    small=[]
    for p in range(2,b+1):
        if count[p]==count[p-1]:continue
        small.append(p)
        base=count[p-1]
        for x in xs:
            if x<p*p:break
            count[x]-=count[x//p]-base
    return count,small

def vp(x,p):
    must(x>0)
    v=0
    while x%p==0:x//=p;v+=1
    return v

def main():
    n=10**8
    a=n-1
    m=8505000
    L=11
    S=8510000
    count,small=pi_table(a)
    must(len(small)==1229 and count[a]==5761455)
    # This only uses p <= 7,999,999.
    small_sieve,_=pi_table(7999999)
    logt=8*(small_sieve[7999999]-256)
    must(logt>=4000000)
    odd_exceptions=[]
    for p in small:
        h=0
        while p**(h+1)<=a:h+=1
        fac=0
        for r in range(1,2*h+1):
            fac+=vp(r,p)
            diff=r-fac+vp(n,p)-vp(n-r,p)
            if p>2 and diff<=0:odd_exceptions.append(p)
            must(diff+(1 if p==2 else 2)*r>0)
    bad=sorted(set(odd_exceptions))
    must(bad==[3,11,73,101,137] and a%prod(bad)==0)
    must(prod(p**vp(a,p) for p in bad)==a)
    # At most one marked root per small prime, plus all roots without a mark.
    removed=len(small)+82*n//(4000000-1)
    must(n<2**27 and S-removed>=m)
    must(1000*m*L<468*2*n and 6*isqrt(n)*m*L < 2**44)
    scale=1024
    def ceil_log(x):return (x**scale-1).bit_length()
    hist=Counter()
    for q in range(1,isqrt(a)+1):
        lo=a//(q+1)
        hi=a//q
        hist[q]=count[hi]-count[lo]
    must(sum(hist.values())+len(small)==count[a])
    free=m-hist[1]
    below=free*((L+1)**scale).bit_length()-free
    above=ceil_log(m*L+1)+len(small)*ceil_log(n)
    above+=sum(b*ceil_log(2*q*L+1) for q,b in hist.items() if q>=2)
    must(below>above)
    return dict(n=n,pi_n=count[a],small_primes=len(small),
        log2_t_lower_if_many=logt,odd_exceptions=bad,max_discard=removed,
        selected=m,frequency_cap=L,merged_constraints=hist[1],
        log2_available_lower=below//scale,log2_records_upper=-(-above//scale),
        strict_upper_on_s=S)

if __name__=='__main__':print(json.dumps(main(),indent=2))
