"""Quantities for a strict weak local maximum of the seven-site loss.
Requires the position proof, insertion certificate and local kernel arithmetic.
Only integers and rational enclosures enter this verification.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import insertion as old
from insertion import I,S,IDX,ACTIVE,SIG,inverse
from parallel_transport import kernel,D,ERR,curve_check
from verify_correlation import dot, matrix_times as mv, positive_inverse, require, show
import stationary_peak as root

L1,L2=Q(107,100),Q(16,5)
RAD=Q(3,10**6)
U=10**40
PAD=Q(1,10**29)


def pack(x):
    a=I.get(Q(x.lo,root.S))
    b=I.get(Q(x.hi,root.S))
    return I(a.lo,b.hi)


def mag(x):
    return Q(max(abs(x.lo),abs(x.hi)),S)


def encl(x,h):
    return I.get(x)+I(-S,S)*h


def sqrt_upper(x):
    require(x>=0)
    return Q(I.get(x).sqrt().hi,S)


def show_upper(key,x):
    show(key,x,x,18)


def kernel_table(x,der):
    return [[encl(Q(SIG[i]*SIG[j]*kernel(x[i],x[j],U,der),D),PAD)
             for j in IDX] for i in IDX]


def norm(B,p):
    return dot(p,mv(B,p)).sqrt()


def coordinates():
    record=root.certify(verbose=False)
    positions=list(map(pack,record['x']))
    x=[round(Q(v.midpoint()*U,S)) for v in positions]
    require(x[0]==U and x[-1]==2*U and 2*RAD*U<min(b-a for a,b in zip(x,x[1:])))
    require(max(mag(u-Q(v,U)) for u,v in zip(positions,x))<=Q(1,10**33))
    require(Q(ERR,D)+Q(10,10**33)<PAD)
    p=list(map(pack,record['p']))
    require(min(v.lo for v in p)>S*7//100)
    return x,p,positions


def mass_matrix(H,p):
    Q0=inverse(H)
    d=[Q0[i][i].sqrt() for i in IDX]
    M=[[d[i]*d[j]-Q0[i][j] if i!=j else I(0) for j in IDX] for i in IDX]
    require(ACTIVE==(0,3,7))
    a,b,c=M[0][3],M[0][7],M[3][7]
    require(min(a.lo,b.lo,c.lo)>0)
    # Inverse of the zero-diagonal three by three principal submatrix.
    R=[[I(0) for _ in IDX] for _ in IDX]
    for (i,j,k) in ((0,3,7),(3,7,0),(7,0,3)):
        R[i][i]=-M[j][k]/(2*M[i][j]*M[i][k])
        R[i][j]=R[j][i]=1/(2*M[i][j])
    r=mv(R,p)
    require(min(r[j].lo for j in ACTIVE)>0)
    slack=[v-u for v,u in zip(p,mv(M,r))]
    require(min(slack[i].lo for i in IDX if i not in ACTIVE)>S//10**6)
    B=norm(H,p)
    H1=[[a+b for a,b in zip(ar,br)] for ar,br in zip(H,R)]
    C=norm(H1,p)
    v=[x/B for x in mv(H,p)]
    u=[x/C for x in mv(H1,p)]
    # Negative Hessian restricted to the simplex coordinates p_0,...,p_6.
    T=[[(H[i][j]-v[i]*v[j])/B-(H1[i][j]-u[i]*u[j])/C for j in IDX] for i in IDX]
    J=range(7)
    reduced=[[T[i][j]+T[7][7]-T[i][7]-T[7][j] for j in J] for i in J]
    approx=[[Q(b.midpoint(),S) for b in row] for row in reduced]
    err=max(sum(mag(b-val) for b,val in zip(row,pr)) for row,pr in zip(reduced,approx))
    positive_inverse([[val-(err+Q(1,50) if i==j else 0)
                      for j,val in enumerate(row)] for i,row in enumerate(approx)])
    print("Mass curvature: restricted negative Hessian > 0.02 I")
    print("Minimum inactive slack > 1e-6")
    # Explicit optimal face groups in the fixed-mass one-deletion formula.
    L=dot(r,d)
    qr=mv(Q0,r)
    groups={}
    for j in ACTIVE:
        z=[(p[i]+qr[i]-L*Q0[i][j]/d[j])*r[j]*d[j]/L if i!=j else I(0)
           for i in IDX]
        require(min(z[i].lo for i in IDX if i!=j)>0)
        groups[j]=z
    return B,C,groups


def mix(H,Y,p,groups):
    length={j:norm(H,z) for j,z in groups.items()}
    ratio=max(Q((sum(z)/length[j]).hi,S) for j,z in groups.items())
    require(ratio<504 and L2+L1*L1*ratio/2<300)
    gains=[]
    def pos(x):
        return I(max(x.lo,0),max(x.hi,0))
    for i in IDX:
        alpha={j:z[i]/p[i] for j,z in groups.items() if i!=j}
        A={j:dot(Y[i],groups[j])/length[j] for j in alpha}
        for v in A.values():
            left=sum(alpha[k]*pos(A[k]-v) for k in alpha)
            right=sum(alpha[k]*pos(v-A[k]) for k in alpha)
            gains.append(Q((left.sqrt()+right.sqrt()).lo,S)**2/2)
    lower=min(gains)
    show("Minimum rearrangement gain lower certificate",lower,lower,13)
    require(lower>Q('0.0025'))
    require(Q('0.0025')-2*RAD*300>=Q('0.0007'))
    print("Joint quadratic price < 300; net gain >= 0.0007")
    # In the group missing the first atom, shift the second one to the right.
    z=groups[0]
    B=norm(H,p)
    slope=dot(Y[1],z)/length[0]-dot(Y[1],p)/B
    require(z[1].lo>9*S//1000 and slope.hi< -9*S//100)
    require((z[1]/length[0]).hi<12*S)
    require(L2+12*L1*L1<17 and Q('0.09')/17<Q('0.006'))
    require(Q('0.009')*Q('0.09')**2/2==Q('0.00003645'))
    print("Group 1, site 2: mass > 0.009, slope < -0.09, mass/norm < 12")


def far(positions,p,B,C):
    beta,g,delta,_,_=old.system()
    require(max(mag(v) for v in beta)<Q('.021') and mag(delta)<Q('.001'))
    require(Q('1.72')+Q('.001')+149*Q('.021')<5)
    delta_err=mag(C-B-delta)
    dx=max(mag(t-Q(u,old.M)) for t,u in zip(positions,old.X))
    require(dx<Q(4,10**12) and delta_err<Q(1,10**18))
    require(U%old.M==0)
    x=[round(Q(v.midpoint()*U,S)) for v in positions]
    y=[t*(U//old.M) for t in old.X]
    K=[[encl(Q(SIG[i]*SIG[j]*kernel(x[i],y[j],U,0),D),PAD)
        for j in IDX] for i in IDX]
    overlap=dot(p,mv(K,g))/B
    diff=sqrt_upper(2*(1-Q(overlap.lo,S)))
    kappa=Q(9547,10**6)
    require(2*Q(delta.lo,S)>kappa*old.DMAX)
    slack=kappa*(RAD-dx)-2*149*L1*dx-5*diff-150*delta_err
    show_upper('Displacement, upper certificate',dx)
    show_upper('Fit direction distance, upper certificate',diff)
    show('Far-point slack lower certificate',slack,slack,17)
    require(slack>Q(1,10**8))


def main():
    curve_check()
    x,p,positions=coordinates()
    H=kernel_table(x,0)
    Y=kernel_table(x,-1)
    B,C,groups=mass_matrix(H,p)
    mix(H,Y,p,groups)
    far(positions,p,B,C)
    print('All weak-neighbourhood inequalities passed.')


if __name__=='__main__':
    main()
