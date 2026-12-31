"""Finite real tables, exact constraints. Re-use the same interval root as halfupper."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
from fractions import Fraction as F

HERE=Path(__file__).resolve().parent
TOP=HERE.parent/'halfupper'
spec=importlib.util.spec_from_file_location('_halfupper_ia',TOP/'verify.py')
ia=importlib.util.module_from_spec(spec)
spec.loader.exec_module(ia)
I,box,D,field,dot,diff=ia.I,ia.box,ia.D,ia.field,ia.dot,ia.diff


def check(ok,label):
    if not ok:raise ArithmeticError(label)


def intervals(xs):return [x.report() for x in xs]


def scalar(x,scale):return [v*scale for v in x]


def trans(M):return [list(r) for r in zip(*M)]


def mv(M,x):return [dot(a,x) for a in M]


def mm(M,N):return trans([mv(M,c) for c in trans(N)])


def diag(z):return [[x if i==j else box(0) for j in range(len(z))] for i,x in enumerate(z)]


def inverse3(A):
    d=ia.det(*A)
    check(not d.l<=0<=d.h,'determinant')
    return [[(A[(j+1)%3][(i+1)%3]*A[(j+2)%3][(i+2)%3]-
              A[(j+1)%3][(i+2)%3]*A[(j+2)%3][(i+1)%3])/d
             for j in range(3)] for i in range(3)]


def forms(theta):
    u,v,z,w=theta
    a,ap,app=field(u)
    b,bp,bpp=field(v+1)
    c,cp,cpp=field(v)
    d,dp,dpp=field(z)
    e,ep,epp=field(w)
    H=[diff(a,field(box(0))[0]),diff(b,c),diff(d,e)]
    deriv=[ap,diff(bp,cp),dp,scalar(ep,-1)]
    double=[app,diff(bpp,cpp),dpp,scalar(epp,-1)]
    return H,deriv,double,[u+1,2*(v+1),1+z+w],[u,1,-1]


def weights(H):
    # H[0] and H[1] span the two tested coordinates; det(H)=0
    # is part of the certified root equations.
    v,w,g=H
    minor=v[0]*w[1]-w[0]*v[1]
    check(minor.h<0,'A and B independent')
    t=(g[1]*w[0]-g[0]*w[1])/minor
    s=(-g[1]*v[0]+g[0]*v[1])/minor
    rho=[t/(1+s+t),s/(1+s+t),1/(1+s+t)]
    check(min(x.l for x in rho)>0,'positive weights')
    return rho,minor


def curvature(X,rho):
    a,b,c,t,u,v,w,z=X
    H,V,W,N,g=forms([u,v,z,w])
    L=trans([diff(H[0],H[1]),diff(H[2],H[1])])
    row=[rho[0],rho[1],rho[2],rho[2]]
    J=trans([scalar(r,alpha) for alpha,r in zip(row,V)])
    Wd=[alpha*dot([a,b,c],r) for alpha,r in zip(row,W)]
    check(min(d.l for d in Wd)>0,'positive Hessian')
    kink=t+dot([a,b,c],field(v+1)[1])
    check(0<kink.l<=kink.h<D,'interior kink')
    mass=dot(N,rho)
    M=mm(mm(J,diag([1/d for d in Wd])),trans(J))
    G=[[x/(2*mass) for x in line] for line in mm(mm(trans(L),inverse3(M)),L)]
    x,y,Z=G[0][0],G[0][1],G[1][1]
    ratio=y/x
    floor=Z-y*y/x
    check(x.l>0 and floor.l>0,'positive quadratic gap')
    check(box('1.49').h<ratio.l and ratio.h<box('1.53').l,'skew ratio')
    check(x.l>box('0.47').h and x.h<box('0.48').l and floor.l>box('1.68').h and floor.h<box('1.70').l,'lattice cutoff')
    return G,dict(hessian=intervals(Wd),kink=kink.report(),Q=[intervals(r) for r in G],
                  shift=ratio.report(),schur=floor.report())


def h_jac(theta,rho):
    H,V,_,N,g=forms(theta)
    vec=mv(trans(H),rho)
    J=trans([scalar(V[i],rho[j]) for i,j in ((0,0),(2,2),(3,2))])
    return vec,J,dot(N,rho),dot(g,rho)


def bound(X,rho):
    # Uniform nearest-grid lift for every M >= 65536.
    C=[x for x in X[:3]]
    theta=[X[4],X[5],X[7],X[6]]
    H=forms(theta)[0]
    R=[8,5,19]
    _,J,_,_=h_jac(theta,rho)
    B=ia.invert_midpoint(J)
    check(ia.det(*J).l>0 and ia.det(*B).l>0,'invertible')
    shift=mm(B,trans([diff(H[0],H[1]),diff(H[2],H[1])]))
    # alpha_A and alpha_C round to the nearest integer count. alpha_B balances.
    offsets=[F(sum(t.magnitude() for t in row),2*D) for row in shift]
    M=2**16
    def relax(s,r):
        t=box(F(r,M)).h
        return I(s.l-t,s.h+t)
    u,v,z,w=theta
    near=[relax(u,8),v,relax(z,5),relax(w,19)]
    varied=[relax(rho[0],F(1,2)),relax(rho[1],1),relax(rho[2],F(1,2))]
    check(min(v.l for v in near+varied)>0 and near[0].h<D and near[3].l>near[2].h+D,'active faces')
    _,K,mass,_=h_jac(near,varied)
    norms=[sum(F((int(i==j)-dot(row,col)).magnitude()*R[j],D*R[i])
               for j,col in enumerate(zip(*K))) for i,row in enumerate(B)]
    sums=[norm+x/r for norm,x,r in zip(norms,offsets,R)]
    check(max(sums)<1,'strict map')
    W=forms(near)[2]
    second=[dot(C,W[i]) for i in (0,2,3)]
    rows=varied[0],varied[2],varied[2]
    coeff=F(sum(v.h*d.magnitude()*s*s for v,d,s in zip(rows,second,R)),2*mass.l*D)
    check(coeff<77,'uniform rate')
    return dict(from_bits=16,radii=R,det_J=ia.det(*J).report(),
                contraction_upper=ia.decimal(box(max(norms)).h),
                inclusion_upper=ia.decimal(box(max(sums)).h),rate_upper=ia.decimal(box(coeff).h))


def center(x):
    return box(F((x.l+x.h)//2,D))


def nearest(x):
    a=(x.l+D//2)//D
    check(a==(x.h+D//2)//D,'rounding unresolved')
    return a


def candidates(k,rho,Q):
    M=2**k
    mu=rho[0]*M
    nu=rho[2]*M
    q0=nu.l//D
    check(q0==nu.h//D,'uncertain integer')
    prices=[]
    for m in (q0,q0+1):
        y=m-nu
        hint=mu-Q[0][1]/Q[0][0]*y
        j=hint.l//D
        check(j==hint.h//D,'floor')
        for n in (j,j+1):
            x=n-mu
            val=dot([x,y],mv(Q,[x,y]))
            prices.append((val,[n,M-m-n,m]))
    return [p[1] for p in sorted(prices,key=lambda p:p[0].l) if min(p[1])>0]


def kkt(X,rho):
    a,b,c,t,u,v,w,z=X
    H,V,W,N,g=forms([u,v,z,w])
    coeff=[a,b,c]
    pi=[rho[0],rho[1],rho[2],rho[2]]
    mass=dot(rho,N)
    val=dot(rho,g)
    total=mv(trans(H),rho)
    der=trans([scalar(d,p) for d,p in zip(V,pi)])
    gder=[1,0,0,0]
    nder=[1,2,1,1]
    residual=[dot(coeff,h)+n*t-g for h,n,g in zip(V,nder,gder)]
    hessian=[dot(coeff,v) for v in W]
    # Unknown coordinates here are a,b,c,t,u,v,z,w.
    Y=total+[t*mass+dot(total,coeff)-val]+residual
    A=[[box(0)]*4+v for v in der]+[total+[mass]+[x*y for x,y in zip(pi,residual)]]
    A+=[h+[box(n)]+line for h,n,line in zip(V,nder,diag(hessian))]
    return Y,A


def approximate(X,counts):
    rho=[box(F(i,sum(counts))) for i in counts]
    y=list(map(center,X))
    for _ in range(14):
        f,J=kkt(y,rho)
        if max(v.magnitude() for v in f)<10**18:break
        step=mv(ia.invert_midpoint(J),f)
        update=diff(y,step)
        # Correct permutation: y is abctuvwz, step is abctuvzw.
        update[6],update[7]=y[6]-step[7],y[7]-step[6]
        y=list(map(center,update))
    return dict(counts=counts,shape=[ia.decimal(x.l) for x in [y[4],y[5],y[7],y[6]]],
                radius='1e-70')


def finite(case):
    m=case['counts']
    check(len(m)==3 and all(type(i) is int and i>0 for i in m),'counts')
    N=sum(m)
    check(N.bit_count()==1,'power of two rows')
    rho=[box(F(i,N)) for i in m]
    t0=list(map(box,case['shape']))
    check(len(t0)==4 and all(v.l==v.h for v in t0),'rational center')
    rad=box(case['radius'])
    check(rad.l==rad.h and rad.l>0,'radius')
    theta=[v+(I(-rad.h,rad.h) if i!=1 else box(0)) for i,v in enumerate(t0)]
    u,v,z,w=theta
    check(min(x.l for x in theta)>0 and u.h<D and w.l>z.h+D,'positive table')
    vec,A,_,_=h_jac(t0,rho)
    B=ia.invert_midpoint(A)
    _,J,mass,gain=h_jac(theta,rho)
    check(not ia.det(*B).l<=0<=ia.det(*B).h,'preconditioner')
    offset=max(x.magnitude() for x in mv(B,vec))
    norm=max(sum((int(i==j)-dot(row,col)).magnitude() for j,col in enumerate(zip(*J))) for i,row in enumerate(B))
    check(offset*D+norm*rad.h<rad.h*D,'not certified')
    return dict(bits=N.bit_length()-1,counts=m,rate=(gain/mass).report(),
                offset_upper=ia.decimal(offset),contraction_upper=ia.decimal(norm))


def initial():
    data=(TOP/'root.json').read_bytes()
    seed=json.loads(data)
    ia.verify(seed)
    e=box(seed['radius']).h
    X=[box(x)+I(-e,e) for x in seed['center']]
    H,_,_,N,_=forms([X[4],X[5],X[7],X[6]])
    rho,minor=weights(H)
    probs=[x*y/dot(N,rho) for x,y in zip(rho,N)]
    Q,report=curvature(X,rho)
    exclude=0
    while any((r*(1<<exclude)).l//D==(r*(1<<exclude)).h//D
              and (r*(1<<exclude)).l%D!=0 for r in rho):
        exclude+=1
    return X,rho,Q,dict(root_sha256=hashlib.sha256(data).hexdigest(),value=X[3].report(),
             minor=minor.report(),row_fractions=intervals(rho),mass_fractions=intervals(probs),
             dyadic_excluded_through=exclude-1,uniform=bound(X,rho),curvature=report)


def best(X,rho,Q,k):
    choices=[]
    for count in candidates(k,rho,Q):
        try:
            ex=approximate(X,count)
            status=finite(ex)
            choices.append((F(status['rate'][0]),ex))
        except (ArithmeticError,ValueError,StopIteration):pass
    if not choices:raise ValueError('no certified candidate, try a larger number of input bits')
    return max(choices,key=lambda t:t[0])[1]


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--bits',type=int,nargs='+')
    ap.add_argument('--compare',type=Path)
    ap.add_argument('--check-table',type=Path)
    args=ap.parse_args()
    if args.check_table:out=finite(json.loads(args.check_table.read_bytes()))
    else:
        X,rho,Q,report=initial()
        if args.bits:
            out=[best(X,rho,Q,k) for k in args.bits]
        else:
            report['tables']=[finite(item) for item in json.loads((HERE/'tables.json').read_bytes())]
            out=report
    if args.compare:check(out==json.loads(args.compare.read_bytes()),'report mismatch')
    print(json.dumps(out,indent=2))


if __name__=='__main__':main()
