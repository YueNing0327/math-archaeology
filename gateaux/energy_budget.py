"""Uniform operator inequality for all finite supports, via two skeleton steps."""
from fractions import Fraction as Q
from pathlib import Path
import json,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import spectral as s
from verify_correlation import require

NODES=[0,8,24,43,63,84,103,120,128]
R=10**11
TARGET=2368940000

def verify(target=TARGET):
    require(s.P==10**20 and s.F==10**12)
    row=json.loads(Path(__file__).with_suffix('.json').read_text('ascii'))
    a,b=row['A'],row['B']
    for w,degree in ((a,7),(b,8)):
        require(len(w)==8 and all(type(v)==int and 0<v<R for v in w))
        require(all(i>=j for i,j in zip(w,w[1:])))
        require(sum(w[-degree:])>=R)
    require(a[0]==a[1])
    print('Trace budgets times',R,':',sum(a[-7:]),sum(b))
    w=[s.P-((R*R-u*u)*(R*R-v*v)*s.P//R**4) for u,v in zip(a,b)]
    require(all(i>=j for i,j in zip(w,w[1:])) and 8<w[-1])
    x=[s.K*t for t in NODES]
    axes=row['axes']
    require(len(axes)==8 and all(len(z)==9 and all(type(n)==int for n in z) for z in axes))
    frame=s.axis_vectors(axes,[[s.sample(i,j) for j in x] for i in x])
    data=dict(count=9,interval=[0,128],nodes=x,w=[s.P]+[i+1 for i in w],h=target)
    require(s.P-w[0]>=8)
    h,depth=s.uniform(data,frame)
    print('Energy weights (upper numerators / 1e20):',w)
    print('Continuous bound',h,'depth',depth)
    print('Projected cutoff',(h*h-Q(1,10**6))*500)
    require(h<=Q(236894,10**8))
    require((h*h-Q(1,10**6))*500<=Q(2306,10**6))

if __name__=='__main__':
    verify()
