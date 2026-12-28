"""Eight-point strong projected bound, scaled metrics in 1e-3 units.
Only the long-support branch D>99, t2<=50 and t7>=78 is asserted.
Use Python 3.10+, no third-party packages.
"""
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from verify_anchors import (Q,G,D,C,P,N,mul,coordinates,require,scalar_kernel,
                        secants,pair,angular,blend,coeff)

NU=Q(139,100)

def invert(H,negatives):
    n=len(H)
    X=[row+[Q(int(i==j)) for j in range(n)] for i,row in enumerate(H)]
    count=0
    for i in range(n):
        d=X[i][i]
        require(d!=0)
        count+=int(d<0)
        X[i]=[x/d for x in X[i]]
        for k in range(n):
            if k!=i:
                a=X[k][i]
                X[k]=[x-a*y for x,y in zip(X[k],X[i])]
    require(count==negatives)
    return [row[n:] for row in X]


def transpose(A):
    return [list(row) for row in zip(*A)]


def compression(H,points):
    nodes=(0,8,24,43,63,84,103,120,128)
    neighbors=list(zip(nodes,nodes[1:]))
    K=[[Q(sum(G[i][j] for i in a for j in b),D) for b in neighbors]
       for a in neighbors]
    Z=[[Q(u+v,C) for u,v in zip(points[i],points[j])] for i,j in neighbors]
    # Y approximates K^-1 Z, but it is only a trial matrix.
    Y=[[Q(int(P*x),P) for x in row] for row in mul(invert(K,0),Z)]
    require(sum(x*x for row in Y for x in row)<=10**12)
    B=mul(transpose(Z),Y)
    J=mul(transpose(Y),mul(K,Y))
    # Lower bound on Q*WQ: B + B* - J - 10^-9 I.
    scale=Q(51,100)
    T=[[int(i==j)-scale*(B[i][j]+B[j][i]-J[i][j]-Q(i==j,10**9))
        for j in range(N)] for i in range(N)]
    M=[[Q(x,P) for x in row] for row in H]
    R=mul(transpose(M),mul(T,M))
    n2=NU**2
    D0=[[n2*int(i==j)-R[i][j] for j in range(N)] for i in range(N)]
    V=invert(D0,2)
    E=[[n2*x-int(i==j) for j,x in enumerate(row)] for i,row in enumerate(V)]
    require(max(sum(map(abs,row)) for row in E)<=180)
    return [[int(x*C) for x in row] for row in E]


def scalar():
    # A unit of length here is 1e-3.
    tau=Q(123,100)
    e=Q(617,1000)
    d=Q(3,10)
    nu1=Q(162,100)
    c1=Q(824816,10**6)
    r1=Q(26155,10**6)
    c2=Q(856400,10**6)
    r2=Q(36802,10**6)
    base=Q(487,1000)
    F=Q(43,100)
    lim=Q(1632,1000)
    require(1/(tau-e)<lim)
    require(c1>nu1*base and (c1-nu1*base)**2*(1+base**2)>(r1*(lim-F*base))**2)
    q=Q(809,1000)
    require(c2>q and (c2-q)**2*(1+base**2)>(r2*(lim-F*base))**2)
    # 0<=r<=0.3. At r=0 the quadratic decreases, at r=0.3 use
    # weighted Cauchy-Schwarz and the discriminant test.
    A=1+NU**2/q**2
    B=(A-1)*Q(51,49)
    require(NU<=Q(14,10))
    require(B<A and A*e*e<tau*tau)
    h=d*8+e*9
    a=h*e/9
    b=h*(d/8-e/9)
    require(b<0 and (A*b+B*a)**2 < 4*B*b*(A*a-(tau+d)**2))
    print('r <= .300: weighted angular bound passed.')
    # r>=0.3. The stronger candidate bound gives L+b-scaled angular tests.
    lim=Q(1185,1000)
    require(tau+d>1/lim and (tau+d-1/lim)**2>d*d+e*e)
    for span,c,b0,R,minF in [
        (99,c1,Q(49,100),None,Q(2731,1000)),
        (104,Q(864867,10**6),Q(519,1000),Q(48,100),Q(2082,1000)),
        (112,Q(920510,10**6),Q(554,1000),Q(70,100),None)]:
        require(c>nu1*b0 and (c-nu1*b0)**2*(1+base**2)>(r1*(lim-F*base))**2)
        if R is None:
            require(b0*minF>lim)
        else:
            gap=1/(b0*minF) if minF else Q(1000,1004)
            require(tau+R>gap and (tau+R-gap)**2>R**2+e**2)
            for r in [d,R]:
                require((1+1/b0**2)*(r*r+e*e)<(tau+r)**2)
        print('r >= .300: span >',span,'passed.')


def lower99(y):
    return min((blend(y,t)-blend(y,r))*10**6//(36*P)
               for i in range(128-99) for r,t in zip(coeff(i),coeff(i+99)))

def main():
    scalar()
    proposal=json.loads((HERE/'anchor_operators.json').read_text(encoding='ascii'))
    points=coordinates(proposal['axes'])
    A,B=proposal['cases']
    require(A['n']==1407 and B['n']==1620)
    E=compression(A['M'],points)
    W=scalar_kernel(E,points)
    pair(W,secants(W))
    eps,lo=angular(A['y'],A['M'],points,1407)
    require(eps<=36802 and lower99(A['y'])>=856400)
    eps,lo=angular(B['y'],B['M'],points,1620)
    require(eps<=26155 and lower99(B['y'])>=824816 and lo[104]>=864867 and lo[112]>=920510)
    print('Span 99 contrast in 1e-6:',lower99(A['y']),lower99(B['y']))
    print('D>99, t2<=50, t7>=78: C7-||WUp|| <= .001230.')


if __name__=='__main__':
    main()
