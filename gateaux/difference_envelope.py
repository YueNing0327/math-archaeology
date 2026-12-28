"""All translations and dilations of the oriented seventh difference.
Integer bounds over a closed endpoint triangle. Standard library only.
"""
from math import comb,factorial,isqrt
from functools import lru_cache

S=10**32
CUT=21
GRID=10**15*2**16
P=7*GRID
WIDTH=4*P*P
FACT=[factorial(i) for i in range(CUT+2)]
WEIGHTS=tuple((n,m,WIDTH*S//(FACT[n]*FACT[m])) for n in range(1,CUT+1)
              for m in range(1,CUT+1) if FACT[n]*FACT[m]<=S)
ERR=CUT**2+1+4*(CUT+2)*S//((CUT+1)*FACT[CUT+1])
LEFT=(1,-6,15,-20,15,-6,1,0)
RIGHT=(0,-1,6,-15,20,-15,6,-1)
RAW=tuple(a+b for a,b in zip(LEFT,RIGHT))


def require(test):
    if not test:
        raise ArithmeticError('failed certificate')


@lru_cache(maxsize=200000)
def gram(x,y):
    return sum(w//(WIDTH+(n*x-m*y)**2) for n,m,w in WEIGHTS)


def kernel(x,y):
    return gram(x,y) if x<=y else gram(y,x)


def nodes(a,b):
    return tuple(P+(7-j)*a+j*b for j in range(8))


def sesqui(X,Y,z,h):
    return sum(a*b*kernel(x,y) for x,a in zip(X,z) if a for y,b in zip(Y,h) if b)


def norm_range(X,c):
    z=sesqui(X,X,c,c)
    e=ERR*sum(map(abs,c))**2
    return isqrt(S*max(z-e,0)),1+isqrt(S*(z+e))


def lengths(X):
    a,b=norm_range(X,LEFT)
    c,d=norm_range(X,RIGHT)
    return a+c,b+d


TL=827094416986788*2**16
TR=848019605261366*2**16
MIX=503518064192003*2**16
XR=nodes(0,TL)
YR=nodes(GRID-TR,GRID)
ANCHORS=XR+YR
MASSES=tuple(a*MIX for a in RAW)+tuple(a*(GRID-MIX) for a in RAW)
UNIT=10**14
UP=74192340044
LOW=UP-1


def curvature():
    # G_xxyy(t,t) term bound, t in [1,2].
    from fractions import Fraction as Q
    f=lambda u:Q(96*(16-40*u+5*u*u),(4+u)**5)
    upper=Q(72,factorial(27))
    for n in range(1,29):
        for m in range(1,29):
            a=(n-m)**2
            candidates=[f(a),f(4*a)]
            if a<=12<=4*a:
                candidates.append(f(12))
            upper+=Q((n*m)**2,factorial(n)*factorial(m))*max(candidates)
    require(upper<Q('3.086')**2<Q('3.12')**2)


def main():
    curvature()
    require(len(set(ANCHORS))==16)
    require((15*272)**2*factorial(8)<(540*100*16)**2)
    require(1080*UNIT<UP*35**4)
    require(RAW==tuple((-1)**i*comb(7,i) for i in range(8)))
    require(0<TL<GRID and 0<TR<GRID and 0<MIX<GRID)
    require(sum(map(abs,MASSES))==128*GRID)
    lo,den=norm_range(ANCHORS,MASSES)
    require(lo>0 and 0<den)
    total=lengths(XR)[0]*MIX+lengths(YR)[0]*(GRID-MIX)-den
    require(UNIT*total>LOW*128*S*GRID)
    print('Two-template lower verified:',LOW,'x 10^-14',flush=True)
    scale=128*S*den

    @lru_cache(None)
    def inner(x):
        return sum(a*kernel(x,y) for y,a in zip(ANCHORS,MASSES))

    @lru_cache(None)
    def cost(a,b):
        require(0<=a<=b<=GRID)
        X=nodes(a,b)
        value=sum(c*inner(z) for z,c in zip(X,RAW))-ERR*128**2*GRID
        return lengths(X)[1]*den-value*S

    def midpoint(x,y):
        require(all(not((a+b)%2) for a,b in zip(x,y)))
        return tuple((a+b)//2 for a,b in zip(x,y))

    todo=[((0,0),(0,GRID),(GRID,GRID),0)]
    deepest=0
    full=tiny=0
    cuts=0
    while todo:
        x,y,z,k=todo.pop()
        deepest=max(deepest,k)
        if max(b-a for a,b in (x,y,z))*5<=2*GRID:
            tiny+=1
            continue
        largest=max(cost(*j) for j in (x,y,z))
        require(largest*UNIT<=UP*scale)
        # Triangle of coordinate width 2^-k. Value at vertices plus
        # (3.12/4) * 4^-k by Jensen and vector interpolation.
        if (UP*scale-largest*UNIT)*50*4**k>=39*scale*UNIT:
            full+=1
            continue
        cuts+=1
        a,b,c=midpoint(x,y),midpoint(y,z),midpoint(z,x)
        todo.extend([(x,a,c,k+1),(a,y,b,k+1),(c,b,z,k+1),(a,b,c,k+1)])
    require(full+tiny==3*cuts+1)
    print('Vertices evaluated:',cost.cache_info().currsize,'max depth',deepest)
    print('Terminal triangles, full and short:',full,tiny)
    print('Split-cost envelope interval:',LOW,UP,'x 10^-14')


if __name__=='__main__':
    main()
