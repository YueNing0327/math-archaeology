"""Numerical consequences for the next rank-nine search, unscaled lengths."""
from pathlib import Path
from fractions import Fraction as Q
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import parallel_transport as v
from inradius import threshold,require

def bounds():
    v.curve_check()
    peak=max(v.kernel(i,i,512,1) for i in range(512,1025))
    L=Q(10665,10000)
    require(v.sqrt_up((peak+v.ERR)*v.P**2,v.D)+v.up(v.L2,1024)<L*v.P)
    top=threshold(470000,952000)
    require(top==2437739)
    z=Q(23,10**6)
    e=Q(16,10**6)
    k=Q(top,10**9)
    A=Q('1.031')
    m=Q('1.398')
    B=Q('.00252')
    require(k*k+Q('.000617')**2<B*B)
    h=Q('.0001')
    require(8*z*e*(1+A)**2>(L*h*(A+(B+L*h)/m))**2)
    require(2*z>L*Q('.00004313'))
    require(Q(986)+Q(64,23)*Q('5.03')<1000)
    require(Q(986)+(1+Q(64,23))*Q('6.95')-Q('12.3')<1000)
    print('Rank-nine obstruction at an optimum: 23 < z < 2437.739 in units of 1e-6.')
    print('Pair separations in x: like signs > .000100; unlike signs > .00004313.')
    print('Actual obstruction with <=9 runs: z > .00000695.')


if __name__=='__main__':
    bounds()
