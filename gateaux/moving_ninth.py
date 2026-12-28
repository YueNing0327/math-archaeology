"""One continuously moving ninth point, all masses and signs.

Python 3.10+, integer/rational arithmetic only. The default core is the
eight-point lower-bound benchmark. Positions in CORE have denominator 10^6.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, isqrt, lcm
from pathlib import Path
from bisect import bisect_left
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))

from verify_groups import inverse
from verify_correlation import require

CORE = (1000000, 1091000, 1255134, 1408469, 1573821, 1746967, 1913422, 2000000)
TOL = 925000       # 10^-9
NEAR = 20          # 10^-6
M = 128
DEG = 11
GRID = 2*10**6
S = 10**37
N = 34
K = 10**43
B = 10**15
require(GRID % M == 0 and DEG == 11)
require(N*N*Q(1,K)+4*Q(N+2,(N+1)*factorial(N+1)) <= Q(1,S))
require(len(CORE)==8 and tuple(sorted(set(CORE)))==CORE)
require(10**6 <= CORE[0] and CORE[-1] <= 2*10**6)

def ceil(a,b):
    require(b>0)
    return -(-a//b)


def dot(x,y):
    require(len(x)==len(y))
    return sum(a*b for a,b in zip(x,y))

def grid(i):
    return GRID + i*(GRID//M)

F = [factorial(i) for i in range(N+1)]
DEN = 4*GRID**2
@lru_cache(None)
def gram(a,b):
    if a>b:
        return gram(b,a)
    return sum((K*DEN)//((DEN+(i*a-j*b)**2)*F[i]*F[j])
               for i in range(1,N+1) for j in range(1,N+1)) * S//K

def interpolation():
    knots = range(-5,7)
    den = factorial(DEG)*lcm(*(comb(DEG,j) for j in range(DEG+1)))
    cols = []
    for j in knots:
        row = [1]
        divisor = 1
        for i in knots:
            if i!=j:
                row = [v*(1-i)-u*i for u,v in zip(row+[0],[0]+row)]
                divisor *= j-i
        q = [comb(DEG,i)*divisor for i in range(DEG+1)]
        require(all(den % a == 0 for a in q))
        cols.append([t*(den//a) for t,a in zip(row,q)])
    rows=list(zip(*cols))
    require(all(sum(r)==den and sum(map(abs,r))<=4*den for r in rows))
    return den,rows

L,ROWS = interpolation()
BELL = [1]
for a in range(12):
    BELL.append(sum(comb(a,j)*BELL[j] for j in range(a+1)))
REST = ceil(3*BELL[12]*factorial(6)**2*S,M**12)
QERR = S//10**21
RERR = S//10**18
EERR = S//10**16
require(8*2*10**7 <= S//2)
require(32*10**14+1 < QERR)
require(8*(3*QERR+2*10**7)+1 < RERR//8)
require(8*(3*(RERR//8)+2*3*10**7)+3 < EERR//32)
BWEIGHTS = [[(i,h-i,comb(DEG,i)*comb(DEG,h-i))
             for i in range(max(0,h-DEG),min(DEG,h)+1)]
            for h in range(2*DEG+1)]


def halve(row):
    # De Casteljau at 1/2. Integer flooring costs < one unit per level.
    left=[row[0]]
    right=[row[-1]]
    while len(row)>1:
        row=[(u+v)//2 for u,v in zip(row,row[1:])]
        left.append(row[0])
        right.append(row[-1])
    return left,right[::-1]


def halve_all(controls):
    parts=[halve(row) for row in controls]
    return tuple(zip(*parts))


class Fixed:
    def __init__(self,nodes):
        self.nodes=nodes
        x=[2*a for a in nodes]
        G=[[gram(a,b) for b in x] for a in x]
        require(max(map(max,G)) < 3*S)
        det,adj=inverse(G)
        q=[[a*S*S//det for a in row] for row in adj]
        require(max(sum(map(abs,row)) for row in q) + len(q) <= 10**7*S)
        self.q=q
        lows=[row[i]-QERR for i,row in enumerate(q)]
        require(min(lows)>0)
        self.d0=[isqrt((row[i]+QERR)*S)+1 for i,row in enumerate(q)]
        self.k={i:[gram(grid(i),a) for a in x] for i in range(-5,M+6)}
        require(max(max(v) for v in self.k.values()) < 3*S)
        self.r={i:[dot(row,v)//S for row in q] for i,v in self.k.items()}
        require(max(max(map(abs,v)) for v in self.r.values()) <= 3*10**7*S)
        self.W={(i,j):gram(grid(i),grid(j))-dot(self.r[i],self.k[j])//S
                for i in self.k for j in range(max(-5,i-DEG),min(M+5,i+DEG)+1)}

    def controls(self,cell):
        ix=range(cell-5,cell+7)
        rows=[[self.W[i,j] for j in ix] for i in ix]
        row0=[[dot(row,u) for u in ROWS] for row in rows]
        cross=[[dot(t,v)//L**2 for v in zip(*row0)] for t in ROWS]
        e=[sum(a*cross[i][j] for i,j,a in terms)//comb(2*DEG,h)
           for h,terms in enumerate(BWEIGHTS)]
        return [e]+[[dot(t,r)//L for t in ROWS] for r in zip(*(self.r[i] for i in ix))]

    def bound(self,left,controls):
        # All entries rounded in units 1/S. The matrix below encloses e Q(y).
        e,*r=controls
        el=max(0,isqrt(max(0,min(e)-EERR)*S)-REST)
        eh=isqrt((max(0,max(e))+EERR)*S)+1+REST
        if el <= 0:
            return None
        e1=el*el//S
        e2=ceil(eh*eh,S)
        correction=[RERR+ceil(d*REST,S) for d in self.d0]
        v=[(min(c)-a,max(c)+a) for a,c in zip(correction,r)]
        n=len(v)+1
        lo=[[0]*n for _ in range(n)]
        hi=[[0]*n for _ in range(n)]
        lo[-1][-1]=hi[-1][-1]=S
        for i,(a,b) in enumerate(v):
            lo[i][-1]=lo[-1][i]=-b
            hi[i][-1]=hi[-1][i]=-a
            for j,(c,d) in enumerate(v[:i+1]):
                q=self.q[i][j]
                low=min(a*c,a*d,b*c,b*d)+(q-QERR)*(e1 if q>=QERR else e2)
                high=max(a*c,a*d,b*c,b*d)+(q+QERR)*(e2 if q>=-QERR else e1)
                lo[i][j]=lo[j][i]=low//S
                hi[i][j]=hi[j][i]=ceil(high,S)
        k=bisect_left(self.nodes,left)
        order=list(range(n-1))
        order.insert(k,n-1)
        return cost(lo,hi,order,eh)


def cost(lo,hi,order,scale):
    if min(lo[i][i] for i in order)<=0:
        return None
    d=[isqrt(lo[i][i]*S) for i in range(len(order))]
    d1=[isqrt(hi[i][i]*S)+1 for i in range(len(order))]
    require(min(d)>0)
    D=sum(d)
    C=sum(sum(max(abs(l),abs(r)) for l,r in zip(row,col)) for row,col in zip(lo,hi))*S
    H=D+isqrt(max(0,D*D-C))
    a,b=order[0],order[-1]
    rho=ceil(max(abs(lo[a][b]),abs(hi[a][b]))*S*S,d[a]*d[b])
    neg=max(ceil(hi[i][j]*S*S,d1[i]*d1[j] if hi[i][j]<0 else d[i]*d[j])
            for i,j in zip(order,order[1:]))
    if rho>=S or neg>=S:
        return None
    require(-S<neg<=S)
    def value(t):
        return ceil(scale*(isqrt((S+t)*B*B//(S-t))+1),H)
    return value(rho),value(neg)


def chain(full,children):
    first,other=full
    end=max(children[0][0],children[-1][0])
    inside=max(z[1] for z in children[1:-1])
    return first+max(end,inside),other+max(max(z) for z in children)


def core_cost(model):
    lo=[[x-QERR for x in row] for row in model.q]
    hi=[[x+QERR for x in row] for row in model.q]
    return cost(lo,hi,list(range(8)),S)


def verify():
    print("Core numerators, denominator 10^6:",list(CORE))
    print("Remainder bound times 10^37:",REST)
    base=Fixed(CORE)
    children=[Fixed(CORE[:i]+CORE[i+1:]) for i in range(8)]
    prior=core_cost(base)
    fixed=max(prior)
    near=fixed+4*NEAR*(B//10**6)
    target=TOL*(B//10**9)
    require(0<near<target)
    print("Core and near-core upper bounds times 10^15:",fixed,near)
    count={}
    bounds=[0,0]
    touched=[0]*9
    near_count=0
    def walk(cell,depth,c,z):
        nonlocal near_count
        den=M<<depth
        left=Q((den+cell)*10**6,den)
        right=left+Q(10**6,den)
        if any(a-NEAR<=left and right<=a+NEAR for a in CORE):
            near_count+=1
            count[depth]=count.get(depth,0)+1
            return
        if not any(left<=a<=right for a in CORE):
            b=base.bound(left,c)
            if b:
                sides=[m.bound(left,v) for m,v in zip(children,z)]
                if all(sides):
                    sides.insert(bisect_left(CORE,left),prior)
                    values=chain(b,sides)
                    if max(values)<=target:
                        count[depth]=count.get(depth,0)+1
                        for j in range(2):
                            bounds[j]=max(bounds[j],values[j])
                        touched[bisect_left(CORE,left)]+=1
                        return
        if depth>=20:
            raise ArithmeticError(("unresolved",left,right))
        c1,c2=halve_all(c)
        z1,z2=zip(*(halve_all(v) for v in z))
        walk(2*cell,depth+1,c1,z1)
        walk(2*cell+1,depth+1,c2,z2)

    for cell in range(M):
        walk(cell,0,base.controls(cell),[m.controls(cell) for m in children])
    require(sum(Q(n, M<<depth) for depth,n in count.items())==1)
    print("Leaf cells by level:",sorted(count.items()))
    print("Near-core:",near_count,"other cells by insertion position:",touched)
    print("Alternating/nonalternating upper bounds away from near-core times 10^15:",*bounds)
    print("Certified: for all y in [1,2], all signs and data, upper bound 0.%015d" % max(near,*bounds))

if __name__=='__main__':
    verify()
