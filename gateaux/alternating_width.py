"""Exact equality of alternating radius and eight-width for the two Gateaux curves."""
from pathlib import Path
from fractions import Fraction as Q
from math import factorial, comb, lcm, isqrt
from functools import lru_cache
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import positive_rays as old
from verify_correlation import require

dot, mul, tr = old.dot, old.mul, old.tr
H = 10**62
UNIT = 10**88
TERMS = 67
FACT = factorial(TERMS)
WEIGHT = [FACT//factorial(i) for i in range(1,TERMS+1)]
BASE = 4*(128*H)**2
W = tuple(j*H//10**6 for j in old.ANCHORS)
S = old.SIGNS

@lru_cache(None)
def kernel(x, y):
    # value, dx, dy, dxx, dxy, dyy; x and y measured in grid units / H
    if x > y:
        a,b,c,d,e,f = kernel(y,x)
        return a,c,b,f,e,d
    A = BASE
    tv = A*UNIT
    t1 = -2*tv*H
    t2 = 2*tv*H*H
    a=b=c=d=e=f=0
    off = [m*(128*H+y) for m in range(1,TERMS+1)]
    for n, w in enumerate(WEIGHT,1):
        left = n*(128*H+x)
        for m, z in enumerate(WEIGHT,1):
            delta = left-off[m-1]
            q = A+delta*delta
            val = w*z
            a += val*(tv//q)
            g = val*((t1*delta)//(q*q))
            h = val*((t2*(3*delta*delta-A))//(q*q*q))
            b += n*g
            c -= m*g
            d += n*n*h
            e -= n*m*h
            f += m*m*h
    return tuple(v//(FACT**2) for v in (a,b,c,d,e,f))


def derivatives(X, projected):
    if not projected:
        return tuple([[kernel(x,y)[j] for y in X] for x in X] for j in (0,1,3,4))
    T = [[kernel(x,y)[0] for y in W] for x in W]
    A, den = old.spline.inverse(T)
    require(all(sum(map(abs,r))*UNIT<=10**8*den for r in A))
    E, E1, E2 = ([[kernel(x,y)[j] for y in W] for x in X] for j in (0,1,3))
    def pair(a,b):
        return [[v//den for v in row] for row in mul(mul(a,A),b)]
    return pair(E,E), pair(E1,E), pair(E2,E), pair(E1,E1)


def nonsingular_inverse(A):
    # Same fraction-free elimination as spline.inverse, without SPD assumption.
    n = len(A)
    B = [list(row)+[int(i==j) for j in range(n)] for i,row in enumerate(A)]
    den = 1
    for i in range(n):
        p = B[i][i]
        require(p!=0)
        for j in range(n):
            if j==i:
                continue
            a = B[j][i]
            for k in range(i+1,2*n):
                B[j][k], rem = divmod(B[j][k]*p-B[i][k]*a,den)
                require(rem==0)
        den = p
    return [row[n:] for row in B], den


def system(X, projected):
    G,B,C,M = derivatives(X,projected)
    inv, den = old.spline.inverse(G)
    u = [dot(r,S)*UNIT*H//den for r in inv]
    Bu = [dot(r,u) for r in B]
    Cu = [dot(r,u) for r in C]
    F = [dot(r,u)-s*H*UNIT for r,s in zip(G,S)] + Bu[1:-1]
    J = [[H*v for v in G[i]] + [int(i==j)*Bu[i]+u[j]*B[j][i]
                                 for j in range(1,8)] for i in range(9)]
    J += [[H*v for v in B[i]] + [int(i==j)*Cu[i]+u[j]*M[i][j]
                                  for j in range(1,8)] for i in range(1,8)]
    Y, d = nonsingular_inverse(J)
    return u,F,J,Y,d


FULL = (0,
    793301170365972925973866867742058399197407057893628892335304229,
    2447324906511945292907233061954645994315791950605700319919388690,
    4339207813075434154538308686362392837844466482837937684491820680,
    6327786624329154123150130349250962443215590777383370995555402821,
    8355794731387392436093302419563402667637009580690401817501738778,
    10338648139581759513923514093877224707478991424738707415129447953,
    12043750673039445990718606239372733742030583536957915749458067428,128*H)
PROJ = (0,
    790533241166107673970354906452046386882812658856152886591891055,
    2440939905205391731473954682178835123106519689882220556625306314,
    4330699734499351793782941163643281823527817273558203337123635571,
    6319058323622264324761284517317562770876834388356214062791559197,
    8348290370821868981204833891839637339272500649916121327696564907,
    10333109462873464721573116124221905841833803148213840697315291031,
    12041583220702426663526965547784792933719260830315993972683037582,128*H)


def certify_root(X, projected):
    require(len(X)==9 and X[0]==0 and X[-1]==128*H)
    require(all(b-a>H for a,b in zip(X,X[1:])))
    require(all(min(x%(H//2), H//2-x%(H//2))>H//1000 for x in X[1:-1]))
    u,F,J,Y,d = system(X,projected)
    scale = H*UNIT
    require(max(map(abs,F))*10**60 < scale)
    require(all(150000*H<s*v<500000*H for v,s in zip(u,S)))
    require(2*10**6*H < dot(S,u) < 3*10**6*H)
    require(all(sum(map(abs,r))*scale < 10**7*abs(d) for r in Y))
    require(mul(Y,tr(J)) == [[d*int(i==j) for j in range(16)] for i in range(16)])
    G = derivatives(X,projected)[0]
    inv, den = old.spline.inverse(G)
    require(all(sum(map(abs,r))*UNIT < 10**6*den for r in inv))
    require(all(S[i]*S[j]*t*UNIT > den for i,r in enumerate(inv) for j,t in enumerate(r)))
    return u


def center_map(rows, X, u):
    L = 10**50
    def spline_row(x):
        j = min(255,2*x//H)
        t = 2*x-j*H
        b = [comb(7,i)*t**i*(H-t)**(7-i) for i in range(8)]
        return [L*dot(b,r)//(H**7*old.SD) for r in tr(rows[j])]
    C = [spline_row(x) for x in X]
    A, d = nonsingular_inverse(list(tr(C[:8])))
    require(mul(A,C[:8]) == [[d*int(i==j) for j in range(8)] for i in range(8)])
    inv = [[Q(t*L,d) for t in r] for r in A]
    require(max(sum(map(abs,r)) for r in tr(inv))<10**4)
    w = [-s*dot(r,C[8])/L for s,r in zip(S,inv)]
    require(min(w)>Q(1,2) and max(w)<4)
    v = [Q(t,dot(S,u)) for t in u]
    target = [[s*u[i]*(int(i==j)-s*v[j])/(u[8]*w[i]) for j in range(9)]
              for i,s in enumerate(S[:8])]
    Z = mul(tr(target),tr(inv))
    return [[(v*ZD)//1 for v in r] for r in Z]


ZD = 10**32
D = old.D
STEP = H//2
SAMPLE_GRID = H//10**6
NLOW = 34
SMALL = 10**47
FA = factorial(NLOW)
WE = [FA//factorial(i) for i in range(1,NLOW+1)]


@lru_cache(None)
def value(x,y):
    if x>y:
        return value(y,x)
    if x%SAMPLE_GRID==0 and y%SAMPLE_GRID==0:
        return old.sample(x//SAMPLE_GRID,y//SAMPLE_GRID)
    off = [m*(128*H+y) for m in range(1,NLOW+1)]
    total = 0
    for n, w in enumerate(WE,1):
        left = n*(128*H+x)
        total += w*sum(v*((BASE*SMALL)//(BASE+(left-b)**2)) for v,b in zip(WE,off))
    return total*D//(FA**2*SMALL)


def ordinary_gram(projected):
    if not projected:
        return value
    B = [[value(x,y) for y in W] for x in W]
    A, d = old.spline.inverse(B)
    require(all(sum(map(abs,r))*D<10**8*d for r in A))
    @lru_cache(None)
    def row(x):
        v = [value(x,y) for y in W]
        q = [dot(r,v) for r in A]
        require(sum(map(abs,q))<100*d)
        return v,q
    @lru_cache(None)
    def projected_value(x,y):
        return dot(row(x)[0],row(y)[1])//d
    return projected_value


def check_remainder():
    bell = [1]
    for i in range(16):
        bell.append(sum(comb(i,j)*a for j,a in enumerate(bell)))
    def term(n):
        return Q(272*bell[n],100*256**n)*old.root(Q(comb(2*n,n),4**n))
    require(old.remainder()<Q(1,10**16))
    for r, err in [(1,Q(5,10**15)),(2,Q(1,10**13))]:
        bound = factorial(13)*sum(comb(r,j)*factorial(14)//factorial(14-j)*
                                  factorial(r-j)*term(14+r-j) for j in range(r+1))
        require(bound < err)


def control_norms(coeff, gram, den):
    v = coeff
    for r in range(3):
        n = len(v)-1
        for c in v:
            require(sum(map(abs,c))<10**7*den)
            val = dot(c,[dot(t,c) for t in gram])
            require(100*val < 361*D*den**2)
        v = [[n*(y-x) for x,y in zip(a,b)] for a,b in zip(v,v[1:])]


def differences(v):
    return [(len(v)-1)*(b-a) for a,b in zip(v,v[1:])]


def verify_cells(rows, X, u, Z, projected):
    g = ordinary_gram(projected)
    gram = [[g(x,y) for y in X] for x in X]
    vd, zd = factorial(13), old.SD*ZD
    da, db, dc = D*vd*zd, D*zd**2, D*vd**2
    p = dot(S,u)
    n = 40
    common = lcm(*(comb(n,j) for j in range(n+1)))
    den = common*da**2*p
    contacts = [min(255,x//STEP) for x in X]
    require(len(set(contacts))==9)
    bounds = [10**15]*3
    for cell in range(256):
        start = min(243,max(0,cell-6))
        nodes = [i*STEP for i in range(start,start+14)]
        V = old.lagrange(cell-start)
        QZ = mul(rows[cell],Z)
        control_norms(QZ, gram, zd)
        B = [[comb(7,j)*x for x in r] for j,r in enumerate(QZ)]
        for arr, d in [(V,vd),(B,zd)]:
            require(all(sum(map(abs,r)) <= 5000*d*comb(len(arr)-1,j)
                        for j,r in enumerate(arr)))
        cross = [[g(x,y) for y in X] for x in nodes]
        local = [[g(x,y) for y in nodes] for x in nodes]
        a = old.inner(V,B,cross)
        b = old.inner(B,B,gram)
        c = old.inner(V,V,local)
        require(all(10*r>da*comb(20,i) for i,r in enumerate(a)))
        require(all(10*r>db*comb(14,i) for i,r in enumerate(b)))
        t = [x*p-H*dc*comb(26,i) for i,x in enumerate(c)]
        values = [(x*p-y)*(common//comb(n,i)) for i,(x,y) in
                  enumerate(zip(old.convolution(a,a),old.convolution(b,t),strict=True))]
        if cell==0:
            v = differences(values)
        elif cell==255:
            v = [-x for x in differences(values)]
        elif cell in contacts:
            v = differences(differences(values))
        else:
            v = values
        category = 2 if cell in (0,255) else int(cell in contacts)
        scale = 10**9 if category else 10**12
        require(min(v)*scale>den)
        bounds[category] = min(bounds[category],min(v)*10**15//den)
    return bounds


def main():
    require(Q(40,UNIT)+Q(48,factorial(TERMS-1))<Q(1,10**85))
    require(Q(4,SMALL)+Q(4*(NLOW+2),(NLOW+1)*factorial(NLOW+1))<Q(1,D))
    _, rows = old.spline.positive_curve()
    require(len(rows)==256 and old.N==14 and D==10**38)
    check_remainder()
    for X,projected in [(FULL,False),(PROJ,True)]:
        u = certify_root(X,projected)
        Z = center_map(rows,X,u)
        bounds = verify_cells(rows,X,u,Z,projected)
        mass = dot(S,u)
        err = 9*(H//10**48)
        k = isqrt((H*10**100)//(mass+err))
        require(k**2*(mass+err)<H*10**100<(k+1)**2*(mass-err))
        print('P0' if projected else 'Full', ': verified stationary box of radius 1e-48.')
        print('Lower controls times 1e15 (247 remote, 7 interior, 2 end):',bounds)
        print('A9 = d8, floor after scaling by 1e50:', k)


if __name__=='__main__':
    main()
