"""Arbitrary finite support: rational spectral-tail check."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from shifted_ball import Q,E,A,require,out,check

def step(c,u,x):
    # theta_j <= c on the initial spectrum; theta_{j-1} <= u at every step.
    rate=max(0,1-(2-u)*c,(u-c)/2)
    return c+x*rate

def run(label,z,h,eta,D):
    t=z+h
    f=2*t-eta*t*t-D/(1+eta)-h*h
    require(f>4 and z*z>E)
    x=E/(f-E)
    # theta_4 <=4/5; theta_5 and theta_6 initially bounded by Newton.
    main=step(Q(3,7),step(Q(8,15),Q(4,5),x),x)
    tail=step(Q(4,7),step(Q(3,5),Q(4,5),x),x)
    w=E/z**2
    require(0<main<tail<1)
    alpha=1/((1-w)/(1-main)+w/(1-tail))
    print(label,'alpha >=',out(alpha))
    require(alpha>Q(514,1000))
    check(label,z,h,eta,D,alpha)

if __name__=='__main__':
    run('Any P>=P0',Q(1837,1000),Q(133,100),Q(6,1000),Q(195,1000))
    run('Identity',Q(1740,1000),Q(130,100),Q(0),Q(0))
