"""Bounds for the exact analytic onset at the maximum allowed cell size."""
from pathlib import Path
import argparse,json,sys
from importlib.util import spec_from_file_location, module_from_spec

HERE=Path(__file__).resolve().parent
spec=spec_from_file_location('halfupper_root',HERE/'verify.py')
ia=module_from_spec(spec)
spec.loader.exec_module(ia)


def compute():
    d=json.loads((HERE/'root.json').read_bytes())
    ia.verify(d)
    r=ia.box(d['radius'])
    a,b,c,t,u,v,w,z=[ia.box(x)+ia.I(-r.h,r.h) for x in d['center']]
    def point(s):return ia.field(ia.box(s))
    def val(s):return point(s)[0]
    def first(s):return point(s)[1]
    def second(s):return ia.dot([a,b,c],point(s)[2])
    def wedge(x,y):return x[0]*y[1]-x[1]*y[0]
    A=ia.diff(val(u),val(0))
    B=ia.diff(val(v+1),val(v))
    C=ia.diff(val(z),val(w))
    ia.require(wedge(A,B).h<0,'independent rows')
    rho=[-wedge(C,B)/wedge(A,B),-wedge(A,C)/wedge(A,B),ia.box(1)]
    vec=[first(u),ia.diff(first(v+1),first(v)),first(z),[-x for x in first(w)]]
    m=[ia.det(A,B,col) for col in vec]
    k=[second(u),second(v+1)-second(v),second(z),-second(w)]
    ia.require(all(x.l>0 for x in rho+k),'positive mass and strict contacts')
    ia.require(m[2].h<0 and m[3].h<0,'boundary movement')
    S=sum(rho[i]*m[i]*m[i]/k[i] for i in range(3))
    lam=rho[2]*m[3]/S
    mass=ia.dot(rho,[u+1,2*(v+1),z+w+1])
    slope=-(k[3]+lam*m[3])
    coefficient=-rho[2]*slope/(2*mass)
    ia.require(slope.h<0 and coefficient.l>0,'quadratic onset')
    return dict(verified=True,order=['u','v','z','w'],critical_B=(w+1).report(),
                row_weights=[v.report() for v in rho],m=[x.report() for x in m],
                k=[x.report() for x in k],S=S.report(),multiplier=lam.report(),
                slope=slope.report(),coefficient=coefficient.report())


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--compare',type=Path)
    a=p.parse_args()
    ans=compute()
    if a.compare:
        ia.require(ans==json.loads(a.compare.read_bytes()),'different certificate data')
        print('PASS: strict onset and quadratic coefficient')
    else:print(json.dumps(ans,indent=2))
