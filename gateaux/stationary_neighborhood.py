"""A continuous box around both the rounded and the genuine sites."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from stationary_peak import (Q,S,I,Jet,N,J,VARS,START,CENTRE,RAD,kernel,ERR,SIG,
                     require,show,dot,mv,mul,inv,evaluate,curvature,envelope)

WIDTH=S//10**11


def widen(t,v):
    return I(t.lo-v,t.hi+v)


def bound_matrices(base,r):
    # K=XQ is the matrix of coordinates of each projected derivative.
    X=[[w.x for w in row] for row in base['X']]
    A=[[w.x for w in row] for row in base['A']]
    K=mul(X,A)
    Y=[]
    Z=[]
    pts=[S]+list(CENTRE[:6])+[2*S]
    for i in N:
        y=[];z=[]
        for j in N:
            f=kernel(pts[max(i,j)],pts[min(i,j)])
            for row,h in ((z,3 if j<=i else 5),(y,4)):
                value=SIG[i]*SIG[j]*f[h]
                row.append(I(value-ERR-68*r,value+ERR+68*r))
        Y.append(y);Z.append(z)
    X=[[widen(t,68*r) for t in row] for row in X]
    # Bootstrap |Qij|<=160^2, |Kij|<=172 by a first-exit bound.
    require(all(A[i][i].hi<156**2*S for i in N))
    require(all(u.mag()<23*S for row in K for u in row))
    require(156**2*S+8*2*160**2*172*r < 160**2*S)
    require(23*S+8*(512+29440+172**2)*r < 24*S)
    AA=[[widen(v,8*2*160**2*24*r) for v in row] for row in A]
    KK=[[widen(v,8*(512+2*172**2)*r) for v in row] for row in K]
    def gradK(KK):
        R=[[Y[i][j]-dot(KK[i],X[j]) for j in N] for i in N]
        B=mul(Z,AA)
        return [[[(B[i][k] if i==j else I(0))+R[i][j]*AA[j][k]-KK[i][j]*KK[j][k]
                  for j in N] for k in N] for i in N]
    rough=gradK(KK)
    KK=[[widen(K[i][k],r*sum(u.mag() for u in rough[i][k])//S+1) for k in N] for i in N]
    DA=[[[-AA[i][j]*KK[j][k]-KK[j][i]*AA[j][k] for j in N] for k in N] for i in N]
    return X,AA,DA,KK,gradK(KK)


def wide(base,r,columns):
    Xraw,AA,DA,KK,DK=bound_matrices(base,r)
    def jets(M,V):
        return [[Jet(M[i][k],[V[i][k][j] for j in columns]+[I(0)]) for k in N] for i in N]
    A=jets(AA,DA)
    K=jets(KK,DK)
    X=[[Jet(v) for v in row] for row in Xraw]
    H=[[Jet(widen(v.x,68*r)) for v in row] for row in base['H']]
    rad=r
    z=CENTRE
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
        gradients.append((-lam[i]*dot(K[i],[v-t for v in a])
                       +sum(A[i][j]*K[i][j]*coeff[j] for j in J))/b
                       -w[i]*sum(K[i])*zeta/R)
    equations=gradients[1:7]+[t*R-b]
    return locals()

def derivatives(base,r):
    first=wide(base,r,[1,2,3,4,5,6])
    ends=wide(base,r,[0,7,2,3,4,5])
    def vec(t,l):
        v=first[t];u=ends[t];c=base[t]
        if l is not None:v,u,c=v[l],u[l],c[l]
        radius=1+r*sum(x.mag() for x in v.d+u.d[:2])//S
        z=widen(c.x,radius)
        return Jet(I(max(z.lo,v.x.lo),min(z.hi,v.x.hi)),v.d)
    for name in ('d','w','a','lam','p','g','beta'):
        first[name]=[vec(name,k) for k in N]
    for name in ('L','C','b','R','t','zeta','delta'):
        first[name]=vec(name,None)
    T=first['equations'][-1].d
    bound=sum(x.mag() for x in T[:6]+ends['equations'][-1].d[:2])
    require(base['equations'][-1].x.mag()*S+r*bound<r*T[-1].lo)
    return first,bound

def whole(verbose=False):
    from parallel_transport import curve_check
    from stationary_peak import certify
    # curve_check supplies L1<1.07 and L2<3.2 on [1,2].
    curve_check()
    require(WIDTH==S//10**11)
    station=certify(False)
    pts=[S]+list(CENTRE[:6])+[2*S]
    require(min(b-a for a,b in zip(pts,pts[1:]))>2*WIDTH)
    require(all(abs(c-S*x//10**12)<WIDTH for c,x in zip(CENTRE[:6],START)))
    require(all((v-I(c)).mag()<WIDTH for v,c in zip(station['x'],pts)))
    init=evaluate(list(CENTRE))
    box,bound=derivatives(init,WIDTH)
    require(bound<10*S)
    curvature(box,verbose)
    F=box['equations']
    T=F[-1].d
    hessian=[[v.d[k]-v.d[-1]*T[k]/T[-1] for k in range(6)] for v in F[:-1]]
    for i,row in enumerate(hessian):
        require(-row[i].hi>6*S+sum(t.mag() for j,t in enumerate(row) if i!=j))
    out=envelope(box,verbose)
    require(out['delta'].lo>79*S//10**5)
    if verbose:
        print('Sum of position-derivative bounds for tR-b < 10.')
        print('Site and t radii about the rational centre: 1e-11.')
        print('Contains reference sites and the stationary sites.')
        print('Uniform -Hessian of optimized log gap on six inner coordinates > 6 I.')
        print('Optimized gap > 0.00079 throughout; gap drop coefficient >= 0.00237.')
    return out


if __name__=='__main__':
    whole(True)
