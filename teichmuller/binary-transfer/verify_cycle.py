"""Small independent grid tests of (1)-(2) in four.md and the triangle certificates.
Coordinate lengths are integer cells of side 1, 2, or 3, normalized by N.
Powers are evaluated at p=13. The (positive) radicals in the chain prices
are enclosed by rational intervals. This is a finite regression test only.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt

g=F(12,13)

def check(ok,d):
    if not ok: raise ArithmeticError(d)

def omega(f):return g*(1-(1-f)**13)
def phi(f):return (1-f)*omega(f)

def lines(m,n):
    return [tuple(bool(m & (1<<(i*n+j))) for i in range(n)) for j in range(n)]

def planes(n):
    # Square plane, rows indexed by j, columns by i.
    scale=10**18
    rad=[F(isqrt((2*n*scale*scale)//l),scale) for l in range(1,n+1)]
    def prices(l):
        if not l: return (F(0),)*3
        f=F(l,n)
        a=2-2*f
        if 2*l>=n:return a,1-f,1-f
        b=f*(2*rad[l-1]-3)
        return a,b,b+2*f/scale
    for m in range(1<<(n*n)):
        I=lines(m,n)
        J=list(zip(*I))
        V=F(sum(map(sum,I)),n*n)
        L=sum(any(r) for r in I)
        bad=sum(any(r[t] and not r[t-1] for t in range(1,n)) for r in I)
        C=F(L*L+bad*bad,n*n)
        if not L:continue
        H=sum(phi(F(sum(sum(r)>t for r in I),L)) for t in range(n))
        C-=F(L,n*n)*H
        K=sum(omega(F(sum(r[t+1:]),n)) for r in I for t in range(n) if not r[t])/(n*n)
        inc=sum(prices(sum(r))[2] for r in I)/n
        next1=sum(prices(sum(r))[0] for r in J)/n
        next2=sum(prices(sum(r))[1] for r in J)/n
        check(C-V+next2>=K and C-V+next1>=inc,(n,m,C,V,K))
    print(n,'by',n,':',1<<(n*n),'masks, both transfers passed')

def triangles():
    # N=2, verify the unscaled projection formulas. T <= gamma times
    # the number of empty lower cells on a cut line with a high cell.
    def B(a):
        return sum(2*x+1 for x,y in a)+sum(sum(y==z for x,y in a)**2 for z in range(2))
    def edge(s):
        d={(y,z) for x,y,z in s}
        e={(y,z) for y,z in d if (0,y,z) not in s}
        ang=sum((1,1,z) in s and (1,0,z) not in s for z in range(2))
        return F(B(d)+B(e),2)-g*ang
    # On this grid a deficit is possible only for t in the high cell,
    # and only if the low prefix of D_z is absent. Integrate that full
    # prefix loss on y<t, ignoring favorable z-row corrections.
    def loss(s):
        d={(x,y) for x,y,z in s}
        return sum(F(2-y,2) for y in range(2) if (1,y) in d and (0,y) not in d)
    total=zero=0
    for m in range(256):
        s={(x,y,z) for x,y,z in product(range(2),repeat=3) if m>>(x*4+y*2+z)&1}
        cost=delta=F(0)
        for _ in range(3):
            cost+=edge(s)
            delta+=loss(s)
            s={(y,z,x) for x,y,z in s}
        check(cost+delta>=3*len(s),(m,cost,delta,len(s)))
        total+=1
        zero+=not delta
    print('three-axis grid:',total,'masks, coarse deficit bound passed;',zero,'zero coarse deficits')

def flow():
    # Circulate integer weights on three internal vertices: compare
    # orientation from the product rule and the scaled edge differences.
    count=0
    for a,b,c,d,e,f in product(range(1,5),repeat=6):
        # 0->1,0->2,1->0,1->2,2->0,2->1
        r=[c*e+c*f+d*e,a*f+a*e+b*f,b*d+a*d+b*c]
        v=a*r[0]-c*r[1]
        check(v==d*r[1]-f*r[2]==e*r[2]-b*r[0]==a*d*e-b*c*f,(a,b,c,d,e,f))
        count+=1
    print('weighted internal triangles:',count,'stationary identities passed')

def shell():
    # Integration and sign example in triangle.md, section 6.
    a=F(3,4)
    check(2*a<3*a*a,'late shell')
    difference=2*a**3+a*a*(1-a)+a*(1-a)-3*a*a*(1-a)
    check(difference==a*(4*a*a-3*a+1)==F(3,4),'integrated shell')
    print('late shells at a=3/4 are negative, total margin:',difference)

if __name__=='__main__':
    for n in (2,3):planes(n)
    triangles()
    flow()
    shell()
