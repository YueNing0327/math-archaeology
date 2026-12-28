"""One two-sleeve bound for the eight-dimensional inverse spectrum."""
from pathlib import Path
from math import isqrt
import sys,json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import spectral as spec
from verify_correlation import require


def check():
    row=json.loads((HERE/'asymmetric_sleeves.json').read_text(encoding='ascii'))
    require(row['count']==8 and row['slices']==[[0,35],[71,128]])
    x=row['nodes']
    require(8<=len(x)<=129 and len(set(x))==len(x))
    require(all(type(i)==int and 0<=i<=128*spec.K for i in x))
    require(len(row['axes'])==7 and all(len(a)==len(x) and all(type(i)==int for i in a)
                                       for a in row['axes']))
    require(type(row['h'])==int and row['h']>0)
    require(len(row['w'])==8 and all(type(i)==int for i in row['w']))
    V=spec.axis_vectors(row['axes'],[[spec.sample(i,j) for i in x] for j in x])
    for l,r in row['slices']:
        h,depth=spec.uniform(dict(row,interval=[l,r]),V)
        require(h*spec.F==row['h'])
        print('Slice',l,r,'depth',depth)
    t,u=row['t'],row['u']
    require(len(t)==len(u)==8 and min(t+u)>=0 and all(type(v)==int for v in t+u))
    require(spec.dot(t,t)<=spec.U**2 and spec.dot(u,u)<=spec.U**2 and u[0]==0)
    z=sum(spec.cube_root((a+b)**2*c*spec.F**3//(spec.U**2*spec.P))
          for a,b,c in zip(t,u,row['w']))
    bound=isqrt(z**3//(spec.F*row['h']**2))
    print("Trace F8 on [0,35] U [71,128] >=",bound)
    require(bound>=1813)
    return bound


if __name__=='__main__':
    check()
