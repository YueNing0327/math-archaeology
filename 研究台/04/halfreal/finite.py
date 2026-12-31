"""Uniform certificate for finite real tables: reduction to three count triples."""
import json,sys,argparse
from pathlib import Path
from fractions import Fraction as F
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from lower import (ia,I,D,box,field,dot,diff,check,trans,mm,mv,scalar,initial,
                   forms,kkt,center,finite,candidates)


def neg(a):
    return [[-x for x in row] for row in a]


def add(A,B):
    return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]


def enlarge(x,r):
    return x+I(-r,r)


def norm(M):
    return max(sum(x.magnitude() for x in v) for v in M)


def information(X,rho):
    a,b,c,t,u,v,w,z=X
    H,V,W,N,g=forms([u,v,z,w])
    coeff=[a,b,c]
    support=[g[i]-t*N[i]-dot(H[i],coeff) for i in range(3)]
    Fp=trans([diff(H[i],H[1])+[support[1]-support[i]]+[box(0)]*4 for i in [0,2]])
    return H,V,W,N,g,support,Fp


def certificate(X,rho,Q,depth):
    # The KKT residual takes abctuvwz as an argument; its Jacobian uses abctuvzw.
    radius=box(F(1,2**depth))
    eps=radius.h
    _,J0=kkt(X,rho)
    B=ia.invert_midpoint(J0)
    S0=neg(mm(B,information(X,rho)[-1]))
    size=norm(S0)
    multiplier=1+size//D
    if (3*size)//2>multiplier*D:multiplier=(3*size)//(2*D)+1
    X1=[enlarge(x,multiplier*eps) for x in X]
    R1=[enlarge(x,m*eps) for x,m in zip(rho,[1,2,1])]
    _,J1=kkt(X1,R1)
    E=[[box(int(i==j))-x for j,x in enumerate(row)] for i,row in enumerate(mm(B,J1))]
    err=norm(E)
    check(err<D and size+err*multiplier<multiplier*D,'uniform contraction')
    # These inequalities hold for the stationary point of every population.
    H,V,W,N,g,L,Fp=information(X1,R1)
    tests=ia.positive_tests(X1)
    tests['A_minus_L0']=L[0]+tests['P(1)-P(0)-1+2t']
    tests['B_minus_L0']=L[1]+tests['P(1)-P(0)-1+2t']
    tests['-Ppp(w)']=dot(X1[:3],W[3])
    tests['Ppp(z)']=dot(X1[:3],W[2])
    tests['x(v) slope positive']=X1[3]+dot(X1[:3],field(X1[5]+1)[1])
    tests['x(v) slope below one']=1-tests['x(v) slope positive']
    check(all(y.l>0 for y in tests.values()),'support signs')
    check(all(y.l>0 for y in R1),'population')
    # Implicit derivative S = -B Fp + E S, throughout the box.
    RHS=neg(mm(B,Fp))
    bound=box(F(norm(RHS),D-err)).h
    S=[[I(-bound,bound) for j in range(2)] for i in range(8)]
    for _ in range(8):
        S=add(RHS,mm(E,S))
    mass=dot(R1,N)
    mass_theta=[R1[0],2*R1[1],R1[2],R1[2]]
    mprime=[N[i]-N[1]+dot(mass_theta,row) for i,row in zip((0,2),trans(S[4:]))]
    Hess=[]
    for i in (0,2):
        # t_i=(L_i-L_B)/mass, and theta derivatives of L vanish.
        row=[]
        for j,Z in enumerate(trans(S)):
            cij=-(dot(diff(H[i],H[1]),Z[:3])+(N[i]-N[1])*Z[3])/mass
            cij-=(L[i]-L[1])*mprime[j]/(mass*mass)
            row.append(-cij/2)
        Hess.append(row)
    dif=max((a-b).magnitude() for r,s in zip(Hess,Q) for a,b in zip(r,s))
    check(dif*1000<D,'curvature approximation')
    # Q positive with lambda_min > 0.25.
    q=Q[0][0]-box('1/4')
    check(q.l>0 and (q*(Q[1][1]-box('1/4'))-Q[0][1]*Q[1][0]).l>0,'eigenvalue')
    return dict(price_radius_bits=depth,raw_multiplier=multiplier,
                derivative_center_bound=ia.decimal(size),
                contraction_upper=ia.decimal(err),margin=ia.decimal(min(d.l for d in tests.values())),
                half_negative_Hessian=[[x.report() for x in row] for row in Hess],
                max_entry_error=ia.decimal(dif))


def points(k,rho,Q):
    check(30<=k<=140,'this precision supports 30..140 input bits')
    n=1<<k
    x0,y0=rho[0]*n,rho[2]*n
    check(y0.l//D==y0.h//D,'row rounding')
    selected=[]
    for j in range(y0.l//D,y0.l//D+2):
        y=j-y0
        if y.l>=box('3/5').h or y.h<=-box('3/5').h:continue
        target=x0-y*(Q[0][1]/Q[0][0])
        check(target.l//D==target.h//D,'column rounding')
        a=target.l//D
        for i in (a,a+1):
            if (target-i).l>=box('7/10').h or (i-target).l>=box('7/10').h:continue
            selected.append([i,n-i-j,j])
    check(1<=len(selected)<=3,'three-branch cutoff')
    return selected


def branch(X,rho,k,counts):
    n=1<<k
    p=[box(F(x,n)) for x in counts]
    check(max((p[j]-rho[j]).magnitude() for j in (0,2))<box(F(1,1<<28)).l,'proportions')
    y=list(map(center,X))
    for _ in range(12):
        f,A=kkt(y,p)
        if max(t.magnitude() for t in f)<10**10:break
        move=mv(ia.invert_midpoint(A),f)
        move[6],move[7]=move[7],move[6]
        y=list(map(center,diff(y,move)))
    radius=box('1e-83')
    larger=[enlarge(x,radius.h) for x in y]
    check(max((a-b).magnitude() for a,b in zip(larger,X))<54*box(F(1,1<<28)).l,
          'local branch')
    residual,J0=kkt(y,p)
    _,J=kkt(larger,p)
    B=ia.invert_midpoint(J0)
    err=max(sum((int(i==j)-dot(row,col)).magnitude()
                for j,col in enumerate(zip(*J))) for i,row in enumerate(B))
    offset=max(v.magnitude() for v in mv(B,residual))
    check(offset*D+err*radius.h<radius.h*D,'branch contraction')
    return dict(counts=counts,center=[ia.decimal(v.l) for v in y],radius='1e-83',
                value=larger[3].report(),inclusion=True)


def maximum(X,rho,Q,k):
    alternatives=[branch(X,rho,k,q) for q in points(k,rho,Q)]
    alternatives.sort(key=lambda a:F(a['value'][0]),reverse=True)
    champion=alternatives[0]
    high=max(r['value'][1] for r in alternatives)
    unique=all(F(champion['value'][0])>F(v['value'][1]) for v in alternatives[1:])
    return dict(bits=k,global_value=[champion['value'][0],high],
                winning_counts=champion['counts'] if unique else None,candidates=alternatives)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--bits',type=int,nargs='+',default=[30,32,48,64,96])
    ap.add_argument('--compare',type=Path)
    args=ap.parse_args()
    X,rho,Q,_=initial()
    rec=certificate(X,rho,Q,28)
    rec['results']=[maximum(X,rho,Q,k) for k in args.bits]
    if args.compare:check(rec==json.loads(args.compare.read_bytes()),'report mismatch')
    print(json.dumps(rec,indent=2))
