"""A lower bound on two-stage linear certificates (not the gap)."""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from spectral import K,D,sample,require

nodes=[0,15,38,55,69,92,115,128]
masses=[94,187,157,78,116,139,149,80]
low=list(map(Q,['.55348','7.19','21.2746','93.436','411','1857','65000','2125000']))

def inertia(a):
    negative=0
    while a:
        v=a[0][0]
        require(v!=0)
        negative+=int(v<0)
        a=[[u-b*c/v for u,c in zip(row[1:],a[0][1:])]
           for row,b in zip(a[1:],a[0][1:])]
    return negative

def check():
    require(len(low)==len(nodes)==len(masses)==8 and sum(masses)==1000)
    require(D==10**38 and K==10**6 and low==sorted(low))
    gram=[[Q(sample(i*K,j*K)-16*(i==j),D)*10**6 for i in nodes] for j in nodes]
    for i,h in enumerate(low):
        shift=[[x-(h*1000/masses[j] if j==k else 0) for k,x in enumerate(row)]
               for j,row in enumerate(gram)]
        count=inertia(shift)
        require(count==i)
        print('Eigenvalue',i+1,'>',h,'inertia',count)
    p=1/sum(1/u for u in low)
    q=low[0]+low[1]-p
    bound=p+1/(1/q+sum(1/u for u in low[2:]))
    print('Linear two-stage lower bound x 1e6, rounded down to 1e-8:',int(bound*10**8))
    require(bound>Q('2.3517')**2)
    print('Two-stage root > .0023517; direct root <= .00234306.')

if __name__=='__main__':
    check()
