"""Verify half.json by integer identities on all compressed row types."""
from collections import Counter
from fractions import Fraction
from math import isqrt
from pathlib import Path
import json

def check(ok):
    if not ok:raise ArithmeticError('invalid half-order certificate')

def facts(counts):
    roots,logs=Counter(),Counter()
    for z,n in counts.items():
        if z==0:continue
        a=max(i for i in range(1,isqrt(z)+1) if z%(i*i)==0)
        roots[z//(a*a)]+=n*a
        k=z
        for i in range(2,z+1):
            while k%i==0:
                logs[i]+=n*z
                k//=i
        check(k==1)
    return sum(n*z for z,n in counts.items()),sum(n*z*z for z,n in counts.items()),logs,roots

obj=json.loads(Path(__file__).with_name('half.json').read_bytes())
t=obj['step']
check(type(t)==int and t>0)
left=Counter()
right=Counter()
A=B=0
for x,y,w in obj['blocks']:
    check(all(type(a)==int for a in (x,y,w)) and min(x,y)>=0 and w>0)
    a,b,c,d=x,y+t,x+t,y
    check(c-a==b-d==t)
    left[a]+=w;left[b]+=w;right[c]+=w;right[d]+=w
    A+=w*max(a,b);B+=w*max(c,d)
check(sum(left.values())==sum(right.values())==2<<obj['input_bits'])
M,E,H,Q=facts(left)
check((M,E,H,Q)==facts(right) and left!=right)
gap=Fraction(B-A,M)
check(gap>Fraction(13359,100000))
print(json.dumps(dict(input_bits=obj['input_bits'],blocks=len(obj['blocks']),step=t,
    max_cell=max(max(left),max(right)),total=M,hits=[A,B],gap=str(gap),
    square_sum=E,matched_log_coefficients=len(H),matched_root_coefficients=len(Q)),indent=2))
