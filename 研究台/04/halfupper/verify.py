"""A contraction box and scalar sign certificates for the half-power sharp bound.
Only integer arithmetic and Python fractions are used. Python 3.10+.
"""
from __future__ import annotations
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from pathlib import Path
import argparse
import json

ROOT = Path(__file__).resolve().parent
PLACES = 100
D = 10**PLACES
TERMS = 110


def require(ok,msg):
    if not ok:
        raise ValueError(msg)


def decimal(v):
    s = str(abs(v)).zfill(PLACES+1)
    return ('-' if v<0 else '') + s[:-PLACES] + '.' + s[-PLACES:]


class I:
    """Closed interval [l/D,h/D]. Store directed integer roundings."""
    __slots__ = 'l','h'

    def __init__(self, l, h):
        require(type(l) is int and type(h) is int and l<=h,'interval endpoints')
        self.l,self.h=l,h

    def __neg__(self):
        return I(-self.h,-self.l)

    def __add__(self,y):
        y=box(y)
        return I(self.l+y.l,self.h+y.h)
    __radd__=__add__

    def __sub__(self,y):return self + (-box(y))
    def __rsub__(self,y):return box(y) + (-self)

    def __mul__(self,y):
        y=box(y)
        v=(self.l*y.l,self.h*y.l,self.l*y.h,self.h*y.h)
        return I(min(v)//D,-((-max(v))//D))
    __rmul__=__mul__

    def reciprocal(self):
        require(not self.l<=0<=self.h,'division by interval containing zero')
        return I((D*D)//self.h,-((-D*D)//self.l))

    def __truediv__(self,y):return self*box(y).reciprocal()
    def __rtruediv__(self,y):return box(y)*self.reciprocal()

    def sqrt(self):
        require(self.l>=0,'negative radicand')
        return I(isqrt(self.l*D),isqrt(self.h*D-1)+1 if self.h else 0)

    def ln(self):
        require(self.l>0,'nonpositive logarithm argument')
        return I(logpoint(self.l).l,logpoint(self.h).h)

    def magnitude(self):
        return max(abs(self.l),abs(self.h))

    def report(self):
        return [decimal(self.l),decimal(self.h)]


def box(x):
    if type(x) is I:return x
    require(type(x) in (int,str,F),'only integers, rational strings, fractions and intervals allowed')
    y=F(x)*D
    return I(y.numerator//y.denominator,-((-y.numerator)//y.denominator))


def core_log(q):
    require(1<=q<=2,'range reduction')
    # 0 <= u <= 1/3.  The omitted positive tail is bounded by replacing
    # each denominator by the first omitted one, then summing geometrically.
    u=box((q-1)/(q+1))
    v=u*u
    term=u
    partial=box(0)
    for j in range(TERMS):
        partial+=2*term/(2*j+1)
        term*=v
    tail=F(2,(2*TERMS+1)*3**(2*TERMS+1))*F(9,8)
    return I(partial.l,partial.h+box(tail).h)


LOG2=core_log(F(2))


@lru_cache(None)
def logpoint(a):
    q=F(a,D)
    k=0
    while q<1:
        q*=2
        k-=1
    while q>=2:
        q/=2
        k+=1
    return core_log(q)+k*LOG2


def field(x):
    if x.l==x.h==0:
        return [box(0),box(0),box(1)],None,None
    require(x.l>0,'differentiation at positive point')
    g=x.ln()
    h=(x+1).ln()
    r=x.sqrt()
    s=(x+1).sqrt()
    V=[x,(x+1)*h-x*g,s-r]
    Vp=[box(1),h-g,(1/s-1/r)/2]
    Vpp=[box(0),-1/(x*(x+1)),(1/(x*r)-1/((x+1)*s))/4]
    return V,Vp,Vpp


def diff(u,v):
    return [x-y for x,y in zip(u,v)]


def dot(x,y):
    return sum((a*b for a,b in zip(x,y)),box(0))


def det(x,y,z):
    return sum(x[i]*(y[(i+1)%3]*z[(i+2)%3]-y[(i+2)%3]*z[(i+1)%3]) for i in range(3))


def system(X):
    a,b,c,t,u,v,w,z=X
    coef=[a,b,c]
    f0,_,_=field(box(0))
    fu,gu,hu=field(u)
    fv,gv,hv=field(v)
    fvp,gvp,hvp=field(v+1)
    fw,gw,hw=field(w)
    fz,gz,hz=field(z)
    A,B,C=diff(fu,f0),diff(fvp,fv),diff(fw,fz)
    qu=dot(coef,gu)
    qv=dot(coef,diff(gv,gvp))
    qw,qz=dot(coef,gw),dot(coef,gz)
    val=[
        u-dot(coef,A)-t*(u+1),qu-1+t,
        1-dot(coef,B)-2*t*(v+1),qv-2*t,
        dot(coef,C)-1-t*(w+z+1),qw-t,qz+t,det(A,B,C)
    ]
    J=[
        [*map(lambda x:-x,A),-u-1,1-qu-t,0,0,0],
        [*gu,1,dot(coef,hu),0,0,0],
        [*map(lambda x:-x,B),-2*(v+1),0,qv-2*t,0,0],
        [*diff(gv,gvp),-2,0,dot(coef,diff(hv,hvp)),0,0],
        [*C,-w-z-1,0,0,qw-t,-qz-t],
        [*gw,-1,0,0,dot(coef,hw),0],
        [*gz,1,0,0,0,dot(coef,hz)],
        [0,0,0,0,det(gu,B,C),det(A,diff(gvp,gv),C),det(A,B,gw),-det(A,B,gz)]
    ]
    return val,[list(map(box,row)) for row in J]


def invert_midpoint(J):
    n=len(J)
    M=[[F(x.l+x.h,2*D) for x in row]+[F(i==j) for j in range(n)] for i,row in enumerate(J)]
    for j in range(n):
        k=next(i for i in range(j,n) if M[i][j])
        M[k],M[j]=M[j],M[k]
        M[j]=[x/M[j][j] for x in M[j]]
        for i in range(n):
            if i!=j:
                M[i]=[a-M[i][j]*b for a,b in zip(M[i],M[j])]
    return [[box(x) for x in row[n:]] for row in M]


def positive_tests(X):
    a,b,c,t,u,v,w,z=X
    p=lambda s:dot([a,b,c],field(box(s))[0])
    q=lambda s:dot([a,b,c],field(box(s))[1])
    r=lambda s:dot([a,b,c],field(box(s))[2])
    return {
        'b':b,'c':c,'t':t,'a+t':a+t,'t-a':t-a,
        'u':u,'1-u':1-u,'v':v,'z':z,'w-z-1':w-z-1,
        "P''(u)":r(u),"-P''(1/5)":-r('1/5'),
        "Q(1/5)-1-t":q('1/5')-1-t,
        "1+t-Q(1/4)":1+t-q('1/4'),
        "Q(1/4)":q('1/4'),
        "P(0)+(1+t)/5-P(1/4)":p(0)+(1+t)/5-p('1/4'),
        "1-t-Q(1)":1-t-q(1),
        "P(1)-P(0)-1+2t":p(1)-p(0)-1+2*t,
        "P''(v+1)-P''(v)":r(v+1)-r(v),
    }


def verify(seed):
    require(seed['names']==list('abctuvwz') and len(seed['center'])==8,'unknown order')
    center = list(map(box,seed['center']))
    radius = box(seed['radius'])
    require(radius.l==radius.h>0 and all(x.l==x.h for x in center),'inexact input')
    X=[x+I(-radius.h,radius.h) for x in center]
    f0,J0=system(center)
    C=invert_midpoint(J0)
    _,J=system(X)
    norm=max(sum((int(i==j)-dot(row,col)).magnitude() for j,col in enumerate(zip(*J))) for i,row in enumerate(C))
    offset=max(dot(row,f0).magnitude() for row in C)
    require(norm<D and offset*D+norm*radius.h<radius.l*D,'failed contraction')
    tests=positive_tests(X)
    require(all(v.l>0 for v in tests.values()),'sign condition failed')
    return {
        'verified':True,'precision_digits':PLACES,'atanh_terms':TERMS,
        'names':seed['names'],'center':seed['center'],'radius':seed['radius'],
        'residual_norm_upper':decimal(offset),
        'contraction_norm_upper':decimal(norm),
        'invariant_box_strict':True,'t_interval':X[3].report(),
        'positive_inequalities':{k:v.report() for k,v in tests.items()}
    }


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('box',nargs='?',type=Path,default=ROOT/'root.json')
    parser.add_argument('--compare',type=Path)
    args=parser.parse_args()
    result=verify(json.loads(args.box.read_bytes()))
    if args.compare:
        require(result==json.loads(args.compare.read_bytes()),'different certificate data')
        print('PASS: strict contraction and',len(result['positive_inequalities']),'strict positive signs')
    else:print(json.dumps(result,indent=2))
