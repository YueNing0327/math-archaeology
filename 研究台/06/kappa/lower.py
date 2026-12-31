"""Centered residue certificate; integer arithmetic with outward-rounded intervals.
Python 3.10+, stdlib only. The LP used for discovery is not part of the proof.
"""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import json


def check(ok,what):
    if not ok:
        raise ArithmeticError(what)


# Every endpoint denotes an integer divided by S.
S=10**320


class Ball:
    __slots__=('l','r')
    def __init__(self,x,y=None):
        if y is not None:
            self.l,self.r=x,y
        elif isinstance(x,int):
            self.l=self.r=x*S
        elif isinstance(x,F):
            self.l=x.numerator*S//x.denominator
            self.r=-((-x.numerator*S)//x.denominator)
        else:
            raise ValueError('integer or rational required')
        check(self.l<=self.r,'outward intervals')
    def __neg__(self):
        return Ball(-self.r,-self.l)
    def __add__(self,y):
        if not isinstance(y,Ball):y=Ball(y)
        return Ball(self.l+y.l,self.r+y.r)
    __radd__=__add__
    def __sub__(self,y):
        return self+(-y)
    def __rsub__(self,y):
        return -self+y
    def __mul__(self,y):
        if not isinstance(y,Ball):y=Ball(y)
        p=[self.l*y.l,self.l*y.r,self.r*y.l,self.r*y.r]
        return Ball(min(p)//S,-((-max(p))//S))
    __rmul__=__mul__
    def __truediv__(self,y):
        if not isinstance(y,Ball):y=Ball(y)
        check(y.l>0 or y.r<0,'nonzero denominator')
        return self*Ball(S*S//y.r,-((-S*S)//y.l))
    def __rtruediv__(self,y):
        return Ball(y)/self
    def radius_bound(self):
        return F(max(-self.l,self.r),S)


def atan(m,n):
    return sum(F((-1)**j,(2*j+1)*m**(2*j+1)) for j in range(n))


def get_pi():
    # Machin formula; adjacent partial sums for each inverse tangent.
    l=16*atan(5,240)-4*atan(239,241)
    u=16*atan(5,241)-4*atan(239,240)
    return Ball(Ball(l).l,Ball(u).r)


PI=get_pi()


def trig(x):
    """Enclose sin(z)/z and cos(z), z=pi sqrt(x), including x=0."""
    v=PI*PI*x/(4**10)
    check(0<=v.l<=v.r<=S,'argument after reduction')
    def start(p):
        t=Ball(0)
        for i in range(100,-1,-1):
            t=F(1,factorial(2*i+p))-v*t
        r=Ball(F(1,factorial(202+p))).r
        return t+Ball(-r,r)
    s,c=start(1),start(0)
    for _ in range(10):
        s,c=s*c,2*c*c-1
    return s,c


h=F(327,1250)
N=180
nodes=[h*i*i for i in (1,2,3,5)]


def W(x):
    return x*((x-1)*(x-2)*(x-3))**2


def R(x):
    return (x-h)*(x-4*h)*(x-9*h)*(x-25*h)


def pole_terms():
    # B(t)=c0/t+sum_j (a_j/(t-j) + b_j/(t-j)^2); mass=sum simple residues.
    c0=-F(25,2)*R(0)/36
    poles={0:(Ball(c0), Ball(0))}
    for j in (F(1),F(2),F(3)):
        s,c=trig(j/h)
        ej=s*j/R(j)
        dlog=(c/s-1)/(2*j)+1/j
        for m in (1,2,3):
            if j!=m:
                ej=ej*(j-m)**2
                dlog=dlog+2/(j-m)
        for x in nodes:
            dlog=dlog-1/(j-x)
        bj=(j*(7-j)-F(25,2))/ej
        aj=(7-2*j)/ej-bj*dlog
        poles[j]=(aj,bj)
    return poles


def witness(path):
    rows=json.loads(path.read_bytes())
    tests=[]
    mu=constant=F(0)
    for kind,pos,weight in rows:
        x,w=F(pos,1000),F(weight,10**12)
        if kind=='moment':
            check(x==1,'moment index')
            mu+=w
            continue
        check(w>0,'positive row multiplier')
        if kind=='adj':
            check(0<x<3 and x not in (1,2),'adjacent constraint')
            v=100*w/(x*(x-1)**2*(x-2)**2)
            constant-=v*(6-2*x)
            tests.extend(((x+1,v),(x,-v)))
        else:
            check(kind in ('lo','hi') and x>=2,'tail constraint')
            tests.append((x*x,(w if kind=='lo' else -w)/(2*x*x-7)))
            constant+=w/2
    check(len(tests)>0,'nonempty witness')
    return constant,mu,tests


def verify(path):
    constant,mu,tests=witness(path)
    check(h*16>4 and h>0,'lattice starts in the tail')
    poles=pole_terms()
    bound=Ball(constant)+mu*sum(a for a,_ in poles.values())
    gamma=[]
    for x,t in tests:
        check(x not in poles and x not in nodes,'regular test')
        c=t*trig(x/h)[0]*W(x)/R(x)
        gamma.append((x,c))
        bound+=c*sum(a/(x-j)+b/(x-j)**2 for j,(a,b) in poles.items())
    subtotal=F(bound.r,S)
    for k in range(4,N+1):
        if k==5:continue
        u=h*k*k
        coeff=mu+sum(c/(x-u) for x,c in gamma)
        # |p(u)-25/2| <= u-7/2.
        subtotal+=abs(2*u*R(u)/W(u))*(u-F(7,2))*coeff.radius_bound()
    # Past N, 2u|R(u)| (u-7/2) / W(u) <= 2/u/(1-12/u) <= 2.01/u.
    gamma_max=sum(c.radius_bound() for _,c in gamma)
    U=h*N*N
    check(2*max(x for x,_ in gamma)<U and 25*h<U and U>12,'tail range')
    check(2/(1-12/U)<=F(201,100),'tail factor')
    debit=F(201,100)/h*(abs(mu)/N+2*gamma_max/(3*h*N**3))
    net=subtotal+debit
    check(net< -F(1,4000),'negative upper on a nonnegative quantity')
    check(PI.l**2>4*h*S*S*F('3.07114984858')**2 and
          PI.r**2<4*h*S*S*F('3.07114984859')**2,'pi/(2 sqrt h)')
    def up(x):
        return -((-x*10**9)//1)
    return {'h':str(h),'through':N,'test_points':len(tests),'moment_multiplier':str(mu),
            'sum_abs_gamma_upper':str(-((-gamma_max)//1)),
            'subtotal_upper_billionths':up(subtotal),'tail_upper_billionths':up(debit),
            'net_upper_billionths':up(net),'strict_bound':'kappa > 3.07114984858'}


if __name__=='__main__':
    print(json.dumps(verify(Path(__file__).with_name('dual.json')),indent=2))
