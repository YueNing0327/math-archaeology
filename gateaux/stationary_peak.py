"""Eight continuously moving sites: a strict stationary maximum.
Python 3.10+, standard library, no external data files.
"""
from math import factorial, isqrt
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_correlation import require, show, positive_inverse

S=10**100
CUT=78
FAC=tuple(factorial(i) for i in range(CUT+1))
ERR=CUT**4+48*S//FAC[CUT-1]+1
TERMS=[(i,j,FAC[i]*FAC[j]) for i in range(1,CUT+1)
       for j in range(1,CUT+1) if FAC[i]*FAC[j]<=S*CUT**2]
J=(0,3,7)
N=range(8)
SIG=[(-1)**i for i in N]
START=[1090999700146,1255134455346,1408468626780,
       1573820897062,1746967381239,1913422418180]
VARS=range(7)

def lower(x):
    return x.numerator*S//x.denominator


class I:
    __slots__=('lo','hi')
    def __init__(self,lo,hi=None):
        self.lo=lo
        self.hi=lo if hi is None else hi
        require(type(lo)==type(self.hi)==int and lo<=self.hi)
    @staticmethod
    def get(x):
        if isinstance(x,I):return x
        return I(lower(x),-lower(-x))
    def __add__(self,x):
        if isinstance(x,Jet):return NotImplemented
        x=I.get(x)
        return I(self.lo+x.lo,self.hi+x.hi)
    __radd__=__add__
    def __neg__(self):
        return I(-self.hi,-self.lo)
    def __sub__(self,x):
        return self+(-x)
    def __rsub__(self,x):
        return -self+x
    def __mul__(self,x):
        if isinstance(x,Jet):return NotImplemented
        x=I.get(x)
        a,b,c,d=self.lo,self.hi,x.lo,x.hi
        vals=[a*c,a*d,b*c,b*d]
        return I(min(vals)//S,-(-max(vals)//S))
    __rmul__=__mul__
    def __truediv__(self,x):
        if isinstance(x,Jet):return NotImplemented
        x=I.get(x)
        require(x.lo>0)
        return self*I(S*S//x.hi,-(-S*S//x.lo))
    def __rtruediv__(self,x):
        return I.get(x)/self
    def sqrt(self):
        require(self.lo>=0)
        return I(isqrt(self.lo*S),isqrt(self.hi*S)+1)
    def mid(self):
        return (self.lo+self.hi)//2
    def mag(self):
        return max(abs(self.lo),abs(self.hi))
    def print(self,label,places):
        show(label,Q(self.lo,S),Q(self.hi,S),places)


class Jet:
    """One interval value and its seven first derivatives."""
    __slots__=('x','d')
    def __init__(self,x,d=None):
        self.x=I.get(x)
        self.d=d if d is not None else [I(0)]*7
    @staticmethod
    def get(x):
        return x if isinstance(x,Jet) else Jet(x)
    def __add__(self,y):
        y=Jet.get(y)
        return Jet(self.x+y.x,[a+b for a,b in zip(self.d,y.d)])
    __radd__=__add__
    def __neg__(self):
        return Jet(-self.x,[-u for u in self.d])
    def __sub__(self,y):
        return self+(-y)
    def __rsub__(self,y):
        return -self+y
    def __mul__(self,y):
        y=Jet.get(y)
        return Jet(self.x*y.x,[a*y.x+self.x*b for a,b in zip(self.d,y.d)])
    __rmul__=__mul__
    def __truediv__(self,y):
        y=Jet.get(y)
        z=self.x/y.x
        return Jet(z,[(a-z*b)/y.x for a,b in zip(self.d,y.d)])
    def __rtruediv__(self,y):
        return Jet.get(y)/self
    def sqrt(self):
        z=self.x.sqrt()
        return Jet(z,[a/(2*z) for a in self.d])


def dot(u,v):
    return sum(a*b for a,b in zip(u,v))

def mv(A,x):
    return [dot(row,x) for row in A]

def mul(A,B):
    T=list(zip(*B))
    return [[dot(a,b) for b in T] for a in A]


def inv(H):
    n=len(H)
    T=[[a.x for a in r]for r in H]
    A=positive_inverse([[Q(x.mid(),S) for x in row] for row in T])
    e=Q(max(sum(x.hi-x.lo for x in row) for row in T),S)
    a=max(sum(map(abs,row)) for row in A)
    require(e*a<1)
    r=e*a*a/(1-e*a)
    B=[[I(lower(x-r),-lower(-x-r)) for x in row] for row in A]
    der=[mul(mul(B,[[-a.d[k] for a in row] for row in H]),B) for k in VARS]
    return [[Jet(B[i][j],[z[i][j] for z in der]) for j in range(n)] for i in range(n)]


@lru_cache(None)
def kernel(x,y):
    # all arguments are scaled by S. f(u)=4/(4+u*u), u=n*x-m*y.
    s2=S*S
    a0=4*S*s2
    a1=-8*s2*s2
    a2=8*S*s2*s2
    h=u=v=r=s=t=0
    for n,m,weight in TERMS:
        z=n*x-m*y
        b=z*z
        den=4*s2+b
        d=den*weight
        h+=a0//d
        d*=den
        first=a1*z//d
        u+=n*first
        v-=m*first
        second=a2*(3*b-4*s2)//(d*den)
        r+=n*n*second
        s-=n*m*second
        t+=m*m*second
    return h,u,v,r,s,t


def response(z,rad):
    x=[S]+z[:6]+[2*S]
    a=[[None]*8 for _ in N]
    c=[[None]*8 for _ in N]
    def box(n):
        err=ERR+68*rad
        return I(n-err,n+err)
    def pair(y,dx,i,dy,j):
        return Jet(y,[int(k<6 and k+1==i)*dx+int(k<6 and k+1==j)*dy for k in VARS])
    for i in N:
        for j in range(i+1):
            h,u,v,r,s,t=[box(SIG[i]*SIG[j]*val) for val in kernel(x[i],x[j])]
            a[i][j]=a[j][i]=pair(h,u,i,v,j)
            c[i][j]=pair(u,r,i,s,j)
            if i!=j:c[j][i]=pair(v,t,j,s,i)
    return a,c

def evaluate(z,rad=0):
    H,X=response(z,rad)
    A=inv(H)
    d=[A[i][i].sqrt() for i in N]
    w=list(map(sum,A))
    C=sum(w)
    B=inv([[A[i][j] for j in J] for i in J])
    t=Jet(I(z[6]-rad,z[6]+rad),[I(0)]*6+[I(S)])
    a=[Jet(0) for _ in N]
    for i,y in zip(J,mv(B,[d[j]+t*w[j] for j in J])):
        a[i]=y
    lam=mv(A,[v-t for v in a])
    L=sum(lam)
    b=dot(lam,[v-t for v in a])-1
    R=(L*L-C).sqrt()
    zeta=1/(L+R)
    delta=zeta/b.sqrt()
    beta=[(v-t)/b.sqrt() for v in a]
    g=[(v-zeta*y)/b.sqrt() for v,y in zip(lam,w)]
    p=[(v-zeta*y)/R for v,y in zip(lam,w)]
    coeff={j:a[j]/d[j] for j in J}
    gradients=[]
    for i in N:
        terms=[(-lam[i]*lam[k]+sum(A[i][j]*A[j][k]*coeff[j] for j in J))/b
               -w[i]*w[k]*zeta/R for k in N]
        gradients.append(dot(X[i],terms))
    equations=gradients[1:7]+[t*R-b]
    return locals()


def midpoint_inverse(equations):
    a=[[Q(v.mid(),S) for v in eq.d]+[Q(i==j) for j in VARS]
       for i,eq in enumerate(equations)]
    for i in VARS:
        pivot=a[i][i]
        require(pivot!=0)
        a[i]=[v/pivot for v in a[i]]
        for j in VARS:
            if j!=i:a[j]=[v-a[j][i]*u for u,v in zip(a[i],a[j])]
    return [[I(round(v*S)) for v in row[7:]] for row in a]

# The rational centre was obtained by Newton iterations. It is only a trial point.
CENTRE=(
 10909997001456531487041761881041747072674945675119111522422706429223695270948700974872289902952781612,
 12551344553440823184946349033000609271272102224632539189184018071339265608032274838277331501417841191,
 14084686267786182009491624000153451716810789368661801885433504435227107059469484656298997909491434201,
 15738208970590886527645828024180769178172562024415595117752232288348840849729819272660804114598510658,
 17469673812351981550411064914284048494787615730503271512639594230190165812544819175140311305274009194,
 19134224181800168088317733529736856775764150364240448792477563077604153561645874474789765276718604054,
 12491790658563941986162669118656997039441282869354293774165511170231886248788389319265705486532085)
RAD=10**25  # True physical radius 1e-75.


def root_test(m,a,verbose):
    B=midpoint_inverse(m['equations'])
    shift=max(u.mag() for u in mv(B,[f.x for f in m['equations']]))
    BJ=mul(B,[f.d for f in a['equations']])
    lip=max(sum((I.get(int(i==j))-t).mag() for j,t in enumerate(row))
            for i,row in enumerate(BJ))
    require(shift*100<RAD and lip*100<S)
    require(shift*S+lip*RAD<S*RAD)
    if verbose:
        print('Root test: displacement / radius < 1/100; contraction < 1/100.')


def curvature(a,verbose):
    F=a['equations']
    T=F[-1].d
    require(T[-1].lo>500*S)
    H=[[v.d[k]-v.d[-1]*T[k]/T[-1] for k in range(6)] for v in F[:-1]]
    # H is the Hessian of log(delta) at the implicit solution. Use its symmetry.
    margin=min(-row[i].hi-sum(t.mag() for j,t in enumerate(row) if i!=j)
               for i,row in enumerate(H))
    require(margin>3*S)
    e=a['gradients']
    require(e[0].x.hi< -3*S and e[7].x.lo>3*S)
    if verbose:
        print('Hessian diagonal margin >',margin*10**6//S,'x 1e-6')
        e[0].x.print('Left endpoint d log(delta)',14)
        e[7].x.print('Right endpoint d log(delta)',14)
        T[-1].print('Partial t of tR-b',14)


def envelope(a,verbose):
    A=[[v.x for v in r] for r in a['A']]
    d=[v.x for v in a['d']]
    p=[v.x for v in a['p']]
    w=[v.x for v in a['w']]
    g=[v.x for v in a['g']]
    lam=[v.x for v in a['lam']]
    m=[v.x for v in a['a']]
    L,C,b,R,t,zeta,delta=[a[k].x for k in ('L','C','b','R','t','zeta','delta')]
    require(t.lo>0 and b.lo>0 and R.lo>0)
    require(all(m[i].lo>0 if i in J else (lam[i]-d[i]).lo>0 for i in N))
    require(min(v.lo for v in p)>7*S//100)
    D=sum(d)
    alpha=dot(m,d)
    gamma=dot(m,w)/C
    rem=dot(m,mv(A,m))-C*gamma*gamma
    require(rem.lo>0 and gamma.lo>0 and (alpha-gamma*L).lo>0)
    gap=(D*D-C).sqrt()
    K=1/((delta*(D+gap))*(delta*(D+gap)))
    mu=2*(1/C+gamma*gamma/rem)-K*(4/(gap*gap)+2*D/(gap*gap*gap))
    require(mu.lo>536*S//10**7)
    for i in range(7):
        require((2*A[i][i+1]-d[i]*d[i+1]).lo>0)
    require((3*D*D*delta*delta-1).lo>0)
    contacts={j:[lam[i]-A[i][j]/d[j] if i!=j else I(0) for i in N] for j in J}
    require(all(q[i].lo>0 for j,q in contacts.items() for i in N if i!=j))
    weights={j:zeta*m[j]*d[j]/(t*R) for j in J}
    groups={j:[weights[j]*y for y in q] for j,q in contacts.items()}
    # Row sorting gains for arbitrary centred splitting.
    def pos(x):
        return I(max(x.lo,0),max(x.hi,0))
    gains=[]
    for i in N:
        u={j:groups[j][i]/p[i] for j in J if j!=i}
        require(min(v.lo for v in u.values())>0)
        require(sum(u.values()).lo<=S<=sum(u.values()).hi)
        row=[z.x for z in a['X'][i]]
        v={j:dot(row,contacts[j])/b.sqrt() for j in u}
        for x in v.values():
            h=sum(u[j]*pos(y-x) for j,y in v.items())
            l=sum(u[j]*pos(x-y) for j,y in v.items())
            y=h.sqrt()+l.sqrt()
            gain=y*y/2
            if i in (0,7):continue
            gains.append(gain.lo)
    require(min(gains)>55*S//10000)
    if verbose:
        mu.print('Envelope curvature lower certificate',13)
        print('Interior sorting gain >',min(gains)*10**12//S,'x 1e-12')
        print('Smallest positive group entry >',
              min(v.lo for j,q in groups.items() for i,v in enumerate(q) if i!=j)*10**12//S,'x 1e-12')
    return dict(p=p,g=g,delta=delta,beta=[v.x for v in a['beta']],groups=groups,
                A=A,d=d,w=w,C=C,b=b,R=R,t=t,lam=lam,contacts=contacts,
                m=m,weights=weights,H=[[v.x for v in r]for r in a['H']])


def certify(verbose=False):
    require(S==10**100 and CUT==78 and RAD==10**25)
    x=[I(S)]+[I(u-RAD,u+RAD) for u in CENTRE[:6]]+[I(2*S)]
    require(all(a.hi<b.lo for a,b in zip(x,x[1:])))
    shift=max((a-Q(b,10**12)).mag() for a,b in zip(x[1:7],START))
    require(shift<4*S//10**12)
    midpoint=evaluate(list(CENTRE))
    box=evaluate(list(CENTRE),RAD)
    root_test(midpoint,box,verbose)
    curvature(box,verbose)
    out=envelope(box,verbose)
    out['x']=x
    if verbose:
        for j,r in enumerate(x[1:7]):
            r.print('x'+str(j+2),40)
        out['t'].print('t',40)
        out['delta'].print('Optimized gap',45)
        print('Maximum shift of a site from the reference < 4e-12')
        print('Widths of certified intervals for delta, p and g, units 1e-100:',
              out['delta'].hi-out['delta'].lo,
              max(x.hi-x.lo for x in out['p']),max(x.hi-x.lo for x in out['g']))
    return out


if __name__=='__main__':
    certify(True)
