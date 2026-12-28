"""A tangent of e_7/e_6 pays for a direct double deletion. Rational arithmetic."""
from fractions import Fraction as Q
from pathlib import Path
import json,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import spectral as s
from verify_correlation import require

NODES=[0,8,24,43,63,84,103,120,128]
TARGET=2343060000

def prices(r):
    require(len(r)==8 and all(type(v)==int and v>0 for v in r))
    C=sum(r)
    E=(C*C-sum(t*t for t in r))//2
    require(E>0 and C*C-sum(t*t for t in r)==2*E)
    a=[Q(y*y*(C*(C-y)-E),E*E) for y in r]
    require(1>a[0] and a[-1]>0 and all(u>=v for u,v in zip(a,a[1:])))
    return a

def verify(target=TARGET):
    require(s.P==10**20 and s.F==10**12)
    row=json.loads(Path(__file__).with_suffix('.json').read_text('ascii'))
    a=prices(row['reciprocal'])
    w=[-(-s.P*t//1) for t in a]
    require(w[0]+8<s.P and w[-1]>8)
    x=[s.K*t for t in NODES]
    axes=row['axes']
    require(len(axes)==8 and all(len(z)==9 and all(type(n)==int for n in z) for z in axes))
    frame=s.axis_vectors(axes,[[s.sample(i,j) for j in x] for i in x])
    data=dict(count=9,interval=[0,128],nodes=x,w=[s.P]+[i+1 for i in w],h=target)
    h,depth=s.uniform(data,frame)
    print('Upper numerators / 1e20:',w)
    print('Continuous bound',h,'depth',depth)
    threshold=(h*h-Q(1,10**6))*500
    print('Projected cutoff',threshold)
    require(h<=Q(234306,10**8) and threshold<=Q(2245,10**6))

if __name__=='__main__':
    verify()
