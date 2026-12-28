"""Nonnegative P-null measures with at most nine sign runs.
9D oriented spline, transfer on the full interval, three-colour local arcs.
Python 3.10+ standard library only; short spans additionally need local_projections.py.
"""
from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, lcm
import sys, json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from verify_secants import (FULL,D,G,U,stencil,hermite,curve,root,rest,decimal,require)
from positive_curve import det
from verify_groups import inverse
from scalar_credit import read as read_old
import local_projections as short
try:
    from math import sumprod as dot
except ImportError:
    from operator import mul as multiply
    def dot(x,y):
        require(len(x)==len(y))
        return sum(map(multiply,x,y))

R=10**16
SCALE=10**42
S=SCALE*factorial(9)
F=10**22
C=lcm(*(comb(9,i) for i in range(10)))
DEN=18*36*U*C
HEAD,TAIL,GAP=90,68,20
LIMIT_LOCAL=Q(835,10**6)
LIMIT_LIFT=Q(165,10**6)
A_LIMIT,B_LIMIT=10**6,10**9
NOISE=Q(1,10**14)
require(FULL==(0,8,24,43,63,84,103,120,128) and D==10**38 and U==10**11)
require(2*300*(4+9*A_LIMIT)**2*10**14<D)
require(4*2*300*A_LIMIT*B_LIMIT*10**14<D)
require(12*300*(A_LIMIT*B_LIMIT)**2*10**4<D)
X=[[r[i] for i in FULL] for r in G]
G0=[X[i] for i in FULL]
S0=[74694927118925, 1002800809119173, -83813085495363, 4342634102632, 6340363538474, -6889125523301, 3192308332587, -818084602074, -69538271192, 590919941308, -436799557634, -3122273546, 83267088934, -22637528603, 12210190204, -4875973863, -1627037611, -334950072, -709131945, 3882521348, -1455059247, -437347879, 452368830, 372514877, -314084962, 0]
Q0=[1459183659565364, -1874071226317839, 1389454280551554, -579776572570541, 198866843665104, 2851756485917, -47304090953279, 37196633083034, -15156081906546, 1251618070951, 3481560721432, -3158106793240, 1414209265429, -177409059028, -285190885673, 291823823172, -150422634106, 31517879722, 25869645838, -35523590738, 26643803073, -11950578968, 3617652997]

def basis(k,j):
    offset=9-j
    return sum((-1)**i*comb(10,i)*(offset-i)**(9-k)*(offset+1-i)**k
               for i in range(offset+1))
@lru_cache(None)
def deconv(n=12):
    nodes=list(range(-(n//2)+1,n//2+1))
    A=[[Q(i**j) for i in nodes] for j in range(n)]
    v=[Q(1)]
    for k in range(1,n):
        v.append(-sum((Q(comb(k,t))*v[t]*sum(Q(basis(0,m)*(m-4)**(k-t),factorial(9)) for m in range(10)) for t in range(k))))
    B=[x+[y] for x,y in zip(A,v)]
    for i in range(n):
        if not B[i][i]:
            a=next(j for j in range(i+1,n) if B[j][i])
            B[i],B[a]=B[a],B[i]
        B[i]=[x/B[i][i] for x in B[i]]
        for j in range(n):
            if i!=j:B[j]=[u-B[j][i]*v for u,v in zip(B[j],B[i])]
    return nodes,[row[n] for row in B]
def sample(j,s0,q0,m):
    t=Q(2*j,m)-1
    c=[Q(1),t]
    for i in range(2,max(len(s0),len(q0))):c.append(2*t*c[-1]-c[-2])
    s=dot(c,s0)/10**15
    q=dot(c[:len(q0)],q0)/10**15
    p=[Q(1),s]
    for _ in range(2,9):p.append(2*s*p[-1]-p[-2])
    return [int(x*SCALE/q) for x in p]
def frame(s0,q0,m=128,deg=12):
    nodes,w=deconv(deg)
    X={j:sample(j,s0,q0,m) for j in range(-4+min(nodes),m+5+max(nodes))}
    C=[[dot(w,row)//1 for row in zip(*(X[j+i] for i in nodes))] for j in range(-4,m+5)]
    return X,C

def tr(A):
    return list(zip(*A))


def mul(A,Bt):
    return [[dot(row,u) for u in Bt] for row in A]


def form(A,v):
    return sum(x*dot(row,v) for row,x in zip(A,v))


def weighted(A,d):
    return [[a*x for x in row] for a,row in zip(d,A)]


def oriented():
    values,controls=frame(S0,Q0,128,10)
    require(len(controls)==137 and all(len(c)==9 for c in controls))
    count=0
    for k in range(9):
        for i in range(k,len(controls)-8+k):
            require(det(controls[:k]+controls[i:i+9-k])>0)
            count+=1
    print("Positive edge minors",count,flush=True)
    B=[[basis(k,j) for j in range(10)] for k in range(10)]
    require(all(min(row)>=0 and sum(row)==factorial(9) for row in B))
    spline=[mul(B,tr(controls[k:k+10])) for k in range(128)]
    require(max(abs(v) for a in spline for r in a for v in r)<=5*S)
    nodes=[[x*F//SCALE for x in values[i]] for i in range(129)]
    return nodes,spline


def maps(lo,hi,rows,p,q,Z):
    require(len(p)==129 and len(q)==hi-lo+1 and min(p+q)>=0)
    require(all(type(x)==int for x in p+q))
    xp=tr(weighted(X,p))
    den,adj=inverse(mul(xp,tr(X)))
    transfer=[[v*D*R//(den*F) for v in r] for r in mul(mul(tr(Z),xp),adj)]
    require(sum(sum(map(abs,r)) for r in transfer)<=B_LIMIT*R)
    E=[[x*(D//F)*R-y for x,y in zip(z,r)] for z,r in zip(Z,mul(X,transfer))]
    local=[[x*(D//F)*R for x in z] for z in Z[lo:hi+1]]
    tmp=tr(weighted(local,q))
    A=mul(tmp,tr(local))
    B=mul(tr(weighted(E,p)),tr(E))
    den,adj=inverse([[u+v for u,v in zip(r,s)] for r,s in zip(A,B)])
    raw=mul(adj,tr(tmp))
    ops=[[[a*t*D*R*R//(den*U) for a,t in zip(row,h)] for row in raw] for h in rows]
    require(all(sum(sum(map(abs,r)) for r in op)<=A_LIMIT*R for op in ops))
    return transfer,ops


def gram_blocks(lo,hi,transfer,operators,ws,scale):
    g=[r[lo:hi+1] for r in G[lo:hi+1]]
    inner=[mul(g,a) for a in operators]
    blocks=[mul(a,tr(b)) for a,b in zip(operators,inner)]
    gram=[[sum(a*z for a,z in zip(ws,entry)) for entry in zip(*rows)] for rows in zip(*blocks)]
    hs=mul(mul(tr(transfer),gram),tr(transfer))
    hs2=Q(sum(dot(x,y) for x,y in zip(hs,G0)),scale*R**4*D**2)
    return gram,inner,root(hs2+Q(1,10**4))

ELEVATE=[[(i,j,(C//comb(9,k))*comb(3,i)*comb(3,j)*comb(3,k-i-j))
          for i in range(4) for j in range(4) if 0<=k-i-j<=3] for k in range(10)]


def cubic_coeff(st,values):
    out=[]
    for terms in ELEVATE:
        row=[sum(w*st[i][r]*values[j] for i,j,w in terms) for r in range(4)]
        require(sum(map(abs,row))<=4*DEN)
        out.append(row)
    return out


def coordinates():
    out=[]
    for k in range(128):
        a,st=stencil(k,129)
        m=cubic_coeff(st,[36*U]*4)
        require(all(sum(map(abs,r))<=2*DEN for r in m))
        out.append(mul(m,tr(X[a:a+4])))
    return out


def certify(item,arc,Z,spline,features):
    # Item gives existing arc index, two optional gaps, transfer/local weights.
    _,a,b,c,d,p,q,*span=item
    lo,hi=arc[:2]
    p0,p1=span or (lo,hi)
    require(all(type(t)==int for t in [lo,hi,p0,p1,a,b,c,d]))
    require(len(span) in (0,2) and 0<=lo<=p0<=a<=b<=c<=d<=p1<=hi<=128)
    if len(arc)==2:
        rows=[[U]*129]
        qs=[1]
    else:
        f,g,_,weight=arc[6:]
        require(type(weight)==int and 0<weight<50)
        require(f[0]==g[-1]==U and f[-1]==g[0]==0)
        qs=[weight,weight,100-2*weight]
        rows=[f,g,[U-x-y for x,y in zip(f,g)]]
    require(all(len(v)==hi-lo+1 and all(type(t)==int for t in v) for v in rows))
    table=[hermite(v) for v in rows]
    require(all(abs(v)<=72*U for t in table for row in t for v in row))
    ranges=curve(table) if len(rows)>1 else None
    T,A=maps(lo,hi,rows,p,q,Z)
    scale=lcm(*qs)
    weights=[scale*sum(qs)//x for x in qs]
    require(sum(weights)<=300*scale)
    gram,inner,hs=gram_blocks(lo,hi,T,A,weights,scale)
    local=transfer=0
    DD=DEN*D*R
    DSR=S*R
    for cell in range(128):
        inside=p0<=cell<p1 and not (a<=cell<b or c<=cell<d)
        if inside:
            n,st=stencil(cell-lo,hi+1-lo)
            coeff=[cubic_coeff(st,t[cell-lo]) for t in table]
            GK=[r[n+lo:n+lo+4] for r in G[n+lo:n+lo+4]]
        for k,(z,v) in enumerate(zip(spline[cell],features[cell])):
            diff=[u*DD-dot(r,v)*S for u,r in zip(z,T)]
            require(max(map(abs,diff))<=S*DD)
            transfer=max(transfer,form(gram,diff))
            if not inside:continue
            en=0
            for m,f,g in zip(weights,coeff,inner):
                mixed=dot(f[k],[dot(u,z) for u in g[n:n+4]])
                en+=m*(form(GK,f[k])*DSR-2*mixed*DEN)
            local=max(local,en*DSR+form(gram,z)*DEN**2)
    L=root(Q(local,scale*D*(DSR*DEN)**2)+NOISE)
    T=root(Q(transfer,scale*D*(S*DD*R)**2)+NOISE)
    # Remainders are added after the 3-column change of coefficients.
    return L,T,hs,ranges


def universe():
    return {(i,j,r,s) for i in range(128-HEAD) for j in range(i+HEAD,128)
            for r in (0,1) for s in (0,1)}


def cover(item,arc,payload):
    lo,hi=arc[:2]
    _,a,b,c,d,_,_,*span=item
    p0,p1=span or (lo,hi)
    f,g,_,q=arc[6:]
    cost,mu,hs,ranges=payload
    unit=36*U
    out={}
    def point(k):
        return Q(g[k-lo]-f[k-lo],U),1-Q(f[k-lo]+g[k-lo],U)
    def secant(first,second):
        v,h=point(first)
        p,z=point(second)
        slope=(z-h)/(p-v)
        return slope,h-v*slope
    for i,j,r,s in sorted(universe()):
        if not p0<=i<j<p1:continue
        if a<b and not (r and i+1<=a<b<=i+GAP):continue
        if c<d and not (s and j+1-GAP<=c<d<=j):continue
        left=j+1-TAIL if r else i+GAP
        right=i+TAIL if s else j+1-GAP
        x=ranges[i-lo]
        y=ranges[j-lo]
        w=Q(y[0]-x[1],unit)
        if w<=0 or x[1]>=0 or y[0]<=0:continue
        gamma=Q(max(x[2],y[2]),unit)
        delta=Q(max(unit+x[1],unit-y[0]),unit)
        if i+1>=left or right>=j:continue
        if point(left)[0]>=0 or point(right)[0]<=0:continue
        sl,al=secant(i+1,left)
        sr,ar=secant(right,j)
        if w*sl<=gamma or -w*sr<=gamma:continue
        L1=1/(w*sl-gamma)
        L2=1/(-w*sr-gamma)
        u=1+2*(L1+L2)*gamma*(1+delta/w)
        v=1+2*(L1*max(0,1-al)+L2*max(0,1-ar))
        amp=root((2*q*u*u+(100-2*q)*v*v)/100)
        rho=cost*amp+6*rest*max(u,v)
        gain=(mu+hs*rest+NOISE)*amp
        out[i,j,r,s]=(rho,gain,amp*hs)
    return out


def short_radius():
    # Reuse the short-support distance certificates, but impose our own
    # slightly tighter radius, including the cubic interpolation remainder.
    nodes,left,right=json.loads((HERE/'local_projections.json').read_text(encoding='ascii'))
    require(len(set(nodes))==len(nodes) and all(type(t)==int and 0<=t<=128 for t in nodes))
    require(short.M==128 and short.rest==rest)
    peak=Q(0)
    for width,rank,windows in [(HEAD,6,left),(TAIL,5,right)]:
        require(len(windows)==129-width)
        for start,row in enumerate(windows):
            require(row and all(type(w)==int and w>0 for w,c in row))
            totals=[0]*(4*width)
            for w,coeff in row:
                ds=list(short.distances(nodes,start,width,rank,coeff))
                require(len(ds)==len(totals))
                totals=[t+w*d for t,d in zip(totals,ds)]
            peak=max(peak,Q(max(totals),short.UNIT*sum(w for w,c in row))+rest)
    return peak


def run():
    radius=short_radius()
    print("Short support radius",decimal(radius,True),flush=True)
    require(radius<Q(786,10**6))
    z,spline=oriented()
    features=coordinates()
    first,extra,items=json.loads((HERE/'oriented_arcs.json').read_text(encoding='ascii'))
    _,old=read_old()
    arcs=old+extra
    require(len(old)==75)
    loc,glob,hs,_=certify([-1,0,0,128,128,*first],[0,128],z,spline,features)
    loc+=rest
    glob+=hs*rest+NOISE
    print("All supports: norm coefficients",decimal(loc,True),decimal(glob,True),flush=True)
    best={}
    for i,item in enumerate(items):
        arc=arcs[item[0]]
        data=certify(item,arc,z,spline,features)
        values=cover(item,arc,data)
        for k,(x,y,coeff) in values.items():
            ratio=max(x/LIMIT_LOCAL,y/LIMIT_LIFT)
            best[k]=min(best.get(k,(100,)),(ratio,i,x,y,coeff))
        if i%10==9:print(i+1,'templates; remaining',len(universe())-sum(x[0]<=1 for x in best.values()),flush=True)
    worst=max((x,k) for k,x in best.items())
    print("Templates",len(items),"cases",len(best))
    print("Local and transfer maxima",decimal(max(x[2] for x in best.values()),True),
          decimal(max(x[3] for x in best.values()),True))
    print("Worst ratio",decimal(worst[0][0],True),"at",worst[1],"template",worst[0][1])
    print("Maximum norm coefficient",decimal(max(x[4] for x in best.values()),True))
    require(loc<Q(2495,10**7) and glob<Q(36,10**6) and hs<4)
    require(best.keys()==universe() and len(best)==2964 and worst[0][0]<=1)
    require(78600**2+24950**2<82465**2 and 82465+16134<98600)
    require(all(x[2]*10**8<=82465 and x[3]*10**8<=16134 and x[4]<=49 for x in best.values()))
    print("With short spans: C7 <= .000986 times mass + 49 times projected norm, <=9 runs.")


if __name__=='__main__':
    run()
