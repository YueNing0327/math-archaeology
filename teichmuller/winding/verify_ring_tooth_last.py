"""Symbolic seed and direct mod-3 Laurent division for ring-tooth-last.md."""
from verify_ring_edge_depth_finite import require, small_bracket
from math import comb
from collections import Counter
from fractions import Fraction as Q
# p^a V^b c^r R^z Y^y
def apply(word,kind):
 T={(int(kind==0),int(kind==1),0,int(kind==2),int(kind==3)):1}
 for k in reversed(word):
  B=Counter()
  for (a,b,r,R,Y),v in T.items():
   for i in range(a+1):
    for n in range(i,(k+i)//3+1):
     sc=0
     for j in range(0,i+1):
      q=Q(1)
      for h in range(n): q*=Q(b+j+2*h,2*(h+1))
      sc+=(-1)**(i-j)*comb(i,j)*q
     sc=sc.numerator*pow(sc.denominator,-1,3)%3
     for m in (range(2*Y,k+i-3*n+1) if R or Y else [0]):
      e=k+i-3*n-m
      if k<=e: continue
      cc=sc*v*comb(a,i)*(-1)**e*comb(k-1,e)*(m+1-2*Y)
      for l in range(n+1):
       B[a-i+e,b+3*n+2*l+m,r+l,R+Y,0]+=cc*(-1)**l*comb(n,l)
  T={k:v%3 for k,v in B.items() if v%3}
 return T
cuts=small_bracket(5,3)
require(all(c % 9 == 0 for c in cuts), "seed denominators")
seed=[]
for kind in [3]:
 sides=[]
 for q in (False,True):
  B=Counter()
  for t,c in enumerate(cuts):
   if c//9%3 and t>=128:
    word=tuple(len(a)+1 for a in format(t,'b').split('1')[1:])
    if q: word=word[::-1];c=-c
    for k,v in apply(word,kind).items():B[k]+=v*(c//9)
  C=Counter()
  for (a,b,r,R,Y),v in B.items():
   for j in range(r+1):
    C[j,a]+=v*(-1)**j*comb(r,j)
  C={k:v%3 for k,v in C.items() if v%3}
  sides.append(C)
  print(kind,q,sorted(C.items()))
 seed.append(sides)

a,b=seed[0]
require({p:(a.get(p,0)-b.get(p,0))%3 for p in set(a)|set(b) if a.get(p,0)!=b.get(p,0)} ==
        {(0,i):1 for i in (0,1,3,4)}, "initial difference")
def bc(a,b):
    t=1
    while b:
        t=t*comb(a%3,b%3)%3
        a,b=a//3,b//3
    return t
for q,m in [(9,1),(27,1),(27,3),(27,5)]:
    d=m*(9*q-1)
    l=(q+m-2)//2
    k=11+9*d//2+9*l
    require(bc(-d//2-1,l)==1, "binomial")
    n=2*d+1
    den=[(-1)**(j+1)*bc(1-k,j+1)%3 for j in range(n+1)]
    den[0]+=1
    require(den[0]%3==2,"denominator")
    v=[]
    for i in range(n+1):
        v.append((-bc(2*d,i)-sum(den[j]*v[i-j] for j in range(1,i+1)))*2%3)
    require(v[-1]==2,(q,m,d,v[-1]))
    print("PASS",q,m,d,v[-1])
