"""A true-loss counterexample above 0.0007944.
All enclosures use rational/integer arithmetic, Python 3.10+.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import factorial
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from orthogonal_obstruction import S, between, box, dot, mv, quad, general_inverse, require
from merge_obstruction import plus, minus, scale, restrict, take, norm

D=10**12
X=(1000000000000,1090999700146,1255134455346,1408468626780,
   1573820897062,1746967381239,1913422418180,1999999000000)
Y=1999999500000
STEP=100000
EPS=Q(1,10**5)
J=(0,3,7)
K=(2,3,4,5,6,7)
T=Q(1249,10**6)
N=48
FAC=[factorial(i) for i in range(N+1)]
ERR=Q(1,10**54)
require(S==10**62 and Q(N*N,S)+Q(100,FAC[N-2])<ERR)


@lru_cache(None)
def kernel(x,y,kind=0):
    a=2*D
    value=0
    for i in range(1,N+1):
        for j in range(1,N+1):
            t=i*x-j*y
            v=a*a+t*t
            if kind==0:
                top,bot=a*a,v
            elif kind==1:
                top,bot=-2*a*a*i*D*t,v*v
            elif kind==2:
                top,bot=2*a*a*i*i*D*D*(3*t*t-a*a),v**3
            elif kind==3:
                top,bot=2*a*a*i*j*D*D*(a*a-3*t*t),v**3
            elif kind==4:  # xxx
                top,bot=24*a*a*i**3*D**3*t*(a*a-t*t),v**4
            elif kind==5:  # xxy
                top,bot=-24*a*a*i*i*j*D**3*t*(a*a-t*t),v**4
            else:
                raise ValueError(kind)
            value+=S*top//(bot*FAC[i]*FAC[j])
    return Q(value,S)


G=[[(-1)**(i+j)*kernel(x,y) for j,y in enumerate(X)] for i,x in enumerate(X)]
H=[[between(t,ERR) for t in r] for r in G]


def entry(x,y,kind=0):
    return between(kernel(x,y,kind),ERR)


def row(y,kind=0):
    return [(-1)**i*entry(y,x,kind) for i,x in enumerate(X)]


def anchors(mix):
    R=general_inverse(G,ERR)
    d=[R[i][i].root() for i in range(8)]
    w=list(map(sum,R))
    # Compute (R_JJ)^-1 by the Schur complement of the other block of H.
    I=(1,2,4,5,6)
    V=general_inverse(restrict(G,I),ERR)
    VJ=[[H[i][j]-dot(take(H[i],I),mv(V,take(H[j],I))) for i in J] for j in J]
    a=[box(0)]*8
    for i,z in zip(J,mv(VJ,[d[i]+T*w[i] for i in J])):
        a[i]=z
    b=[z-T for z in a]
    lam=mv(R,b)
    r=(dot(b,lam)-1).root()
    require(r.lo>0 and all((lam[i]-d[i]).lo>0 for i in I))
    beta=scale(1/r,b)
    p=[box(0)]*8
    for i,t in zip(J,mix):
        q=[lam[j]-R[j][i]/d[i] if j!=i else box(0) for j in range(8)]
        require(min(q[j].lo for j in range(8) if j!=i)>0)
        piece=scale(t/sum(q),q)
        if i==0:
            first=piece
        p=plus(p,piece)
    require(sum(mix)==1 and min(u.lo for u in p)>0)
    return beta,p,first


def extension(A,beta,y):
    c=take(row(y),A)
    V=general_inverse(restrict(G,A),ERR)
    h=(1-quad(V,take(beta,A))).root()
    d=(entry(y,y)-quad(V,c)).root()
    require(h.lo>0 and d.lo>0)
    b=mv(V,take(beta,A))
    price=dot(c,b)+h*d
    z=minus(scale(d/h,b),mv(V,c))
    return price,z,d/h


def run(weights,sign):
    print('old contact weights at scale 1000:',weights)
    beta,p,first=anchors([Q(t,1000) for t in weights])
    sites=(Y-STEP,Y,Y+STEP,Y-2*STEP,Y+2*STEP)
    require(STEP>0 and X[-1]<min(sites)<max(sites)<=2*D)
    data=[extension(K,beta,y) for y in sites]
    require(all(min(t.lo for t in z)>0 for price,z,f in data))
    # Inactive supports: a common unit direction for all five new sites.
    low=S
    for A in combinations(range(8),6):
        if A==K:
            continue
        price,z,r=extension(A,beta,Y)
        for y,(cost,_,_) in zip(sites,data):
            margin=(entry(y,Y)+dot(take(row(y),A),z))/r-cost
            low=min(low,margin.lo)
    print("27 inactive six-sets; common direction margin lower x 1e15:",low*10**15//S)
    require(low>S//10**9)
    price,z,r=data[1]
    z=[box(0)]*2+z
    old=plus(p,scale(EPS,z))
    mass=sum(old)+EPS
    q=old+[box(EPS)]
    H9=[a+[v] for a,v in zip(H,row(Y))]+[row(Y)+[entry(Y,Y)]]
    B=norm(H9,q)
    C=dot(beta,old)+price*EPS
    F=(C-B)/mass
    F.print("nine-site true loss",22)
    require(F.lo>Q(7944,10**7)*S)
    require(all((x/mass).lo*10**12//S==(x/mass).hi*10**12//S for x in q))
    print("nine-site probability floors at scale 1e12:",
          [(x/mass).lo*10**12//S for x in q])
    # Lower bound by the old price vector plus the two new prices.
    a,b=sites[0],sites[2]
    parents=scale(box(Q(1,2)),plus(row(a),row(b)))
    diag=(entry(a,a)+2*entry(a,b)+entry(b,b))/4
    H10=[v+[u] for v,u in zip(H,parents)]+[parents+[diag]]
    B10=norm(H10,q)
    gain=(EPS*((data[0][0]+data[2][0])/2-price)+B-B10)/mass
    gain.print("lower witness for ten-site F minus nine-site F",29)
    # Upper bound: assign each fragment its own old partners, and compensate
    # the change in the first of the three original contact groups.
    zavg=scale(Q(1,2),plus(data[0][1],data[2][1]))
    adjust=scale(EPS,minus(z,[box(0)]*2+zavg))
    require(min(t.lo for t in plus(first,adjust)[1:])>0)
    slack=quad(H,adjust)/(2*norm(H,first)*mass)
    require(slack.hi<S//10**32)
    require(gain.lo>0 if sign==1 else (gain+slack).hi<0)
    print("primal correction to this lower witness < 1e-32")
    # Curvature of the exact price extension at the added atom.
    V=general_inverse(restrict(G,K),ERR)
    c,dc,ddc=[take(row(Y,i),K) for i in range(3)]
    d=(entry(Y,Y)-quad(V,c)).root()
    h=(1-quad(V,take(beta,K))).root()
    dd=(entry(Y,Y,1)-dot(dc,mv(V,c)))/d
    d2=(entry(Y,Y,2)+entry(Y,Y,3)-dot(ddc,mv(V,c))-quad(V,dc)-dd*dd)/d
    curvature=dot(ddc,mv(V,take(beta,K)))+h*d2
    actual=dot(q,row(Y,2)+[entry(Y,Y,2)])/B
    curvature.print("new price second derivative",17)
    actual.print("total direction applied to second derivative",17)
    coefficient=EPS*(curvature-actual)/(2*mass)
    coefficient.print("asymptotic gain over variance",20)
    require((sign*coefficient).lo>0)
    dddc=take(row(Y,4),K)
    d3=(entry(Y,Y,4)+3*entry(Y,Y,5)-dot(dddc,mv(V,c))-
        3*dot(ddc,mv(V,dc))-3*dd*d2)/d
    third=dot(dddc,mv(V,take(beta,K)))+h*d3
    return H9,q,mass,curvature,third,first,dict(zip(sites,data)),C


def transition(a,b):
    H9,q,mass,u2,u3,first,data,C=a
    dq=minus(b[1],q)
    n0=quad(H9,q)
    n1=2*dot(dq,mv(H9,q))
    n2=quad(H9,dq)
    line=row(Y,2)+[entry(Y,Y,2)]
    m0,m1=dot(line,q),dot(line,dq)
    # q(t)=(1-t) q_A+t q_B; both have the same mass.
    require(u2.hi<0 and m0.hi<0 and (m0+m1).hi<0)
    def curvature_sign(t):
        return u2-(m0+t*m1)/(n0+t*(n1+t*n2)).root()
    lo,hi=Q(0),Q(1)
    require(curvature_sign(lo).lo>0 and curvature_sign(hi).hi<0)
    for _ in range(58):
        t=(lo+hi)/2
        r=curvature_sign(t)
        if r.lo>0:
            lo=t
        else:
            require(r.hi<0)
            hi=t
    t=between((lo+hi)/2,(hi-lo)/2)
    t.print("unique vanishing quadratic coefficient at mixing fraction",16)
    norm0=(n0+t*(n1+t*n2)).root()
    line3=row(Y,4)+[entry(Y,Y,4)]
    actual3=(dot(line3,q)+t*dot(line3,dq))/norm0
    u3.print("new price third derivative",10)
    actual3.print("total direction applied to third derivative",10)
    cubic=EPS*(u3-actual3)/(6*mass)
    cubic.print("asymptotic gain over third central moment (fixed skew shape)",13)
    require(cubic.lo>0)
    parent_loss=(C+t*(b[7]-C)-norm0)/mass
    parent_loss.print("true loss at the transition",16)
    qt=plus(q,scale(t,dq))
    first_t=plus(first,scale(t,minus(b[5],first)))
    for sign in (1,-1):
        mirror(sign,data,qt,mass,norm0,first_t)


def mirror(sign,data,q,mass,B,first):
    # x receives 2/3, y receives 1/3.  The two shapes have opposite skew.
    x,y=Y-sign*STEP,Y+2*sign*STEP
    v0,z0,_=data[Y]
    vx,zx,_=data[x]
    vy,zy,_=data[y]
    shift=EPS*((2*vx+vy)/3-v0)
    # D=EPS*(2*v_x+v_y-3*v_Y)/3.  Difference the inner products
    # BEFORE multiplying by the interval enclosure of the parent masses.
    def read(a):
        return row(a)+[entry(a,Y)]
    col=scale(EPS/3,minus(plus(scale(2,read(x)),read(y)),scale(3,read(Y))))
    H3=[[entry(i,j) for i in (x,y,Y)] for j in (x,y,Y)]
    normdiff2=2*dot(q,col)+(EPS/3)**2*quad(H3,[2,1,-3])
    normdiff=normdiff2/((B*B+normdiff2).root()+B)
    lower=(shift-normdiff)/mass
    zbar=scale(Q(1,3),plus(scale(2,zx),zy))
    adjust=[box(0)]*2+scale(EPS,minus(z0,zbar))
    require(min(t.lo for t in plus(first,adjust)[1:])>0)
    correction=quad(H,adjust)/(2*norm(H,first)*mass)
    upper=lower+correction
    require(lower.lo>0 if sign==1 else upper.hi<0)
    require(correction.hi<S//10**32)
    from verify_correlation import show
    show("true gain x 1e26, offsets "+str((-sign,2*sign))+" x 1e-7",
         Q(lower.lo*10**26,S),Q(upper.hi*10**26,S),10)


if __name__=="__main__":
    transition(run((407,165,428),1),run((401,164,435),-1))
