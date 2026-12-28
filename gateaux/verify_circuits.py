"""Integer checks for the nine-to-seven zero-projection branch.
Python 3.10+, standard library. See eight-run-circuits.md for the reductions.
"""
from pathlib import Path
import sys
import json
from math import comb
from fractions import Fraction as Q
HOME=Path(__file__).resolve().parent
sys.path.insert(0,str(HOME))
from verify_secants import D,G,W,FULL,grams,projection,adjacent,stencil,rest,hermite,require,root,decimal
from positive_curve import basis,det,coeff
try:
    from math import sumprod as dot
except ImportError:
    from operator import mul as multiply
    def dot(x,y):
        require(len(x)==len(y))
        return sum(map(multiply,x,y))

GA,X=grams(FULL,W,0,128)
from verify_widths import sample, K as GRID_SCALE
XP=[[dot(r,c) for c in W]for r in [[sample(i*GRID_SCALE//2,j*GRID_SCALE) for j in FULL] for i in range(257)]]
R=10**16   # matrix scale
S=10**22   # sampled positive-curve scale
V=10**12   # scalar polynomial scale
A_LIMIT=10**6
B_LIMIT=10**8
E_LOCAL=Q(900,10**6)
E_LIFT=Q(100,10**6)
NOISE=Q(1,10**14)
require(2*(2*A_LIMIT*3+5)**2*2*10**18<D)
require(D==10**38 and D%S==0)
require(FULL==(0,8,24,43,63,84,103,120,128) and W==adjacent(9))
# Kernel roundoff contributes less than these allowances for both tests.
require(2*6*(2*A_LIMIT*B_LIMIT)**2*10**6<D)
require(2*A_LIMIT**2*(2+4*8*B_LIMIT)*10**14<D)

def mul(a,bt):
    return [[dot(x,y) for y in bt] for x in a]


def tr(a):
    return list(zip(*a))


def curve(a,q):
    out=[]
    for j in range(257):
        s=Q(j-128,128)
        t=[Q(1),s]
        for _ in range(2,len(q)):t.append(2*s*t[-1]-t[-2])
        z=dot(t,q)
        x=s+s*(1-s*s)*dot(t[:len(a)],a)/10**15
        out.append([int(x**k*10**15*D/z) for k in range(8)])
    return out


def positive_curve():
    a,q=[[238096149677966,-28271672917396,-11578425595223,-5584749238029,-4062224697242,11576726220205,-1032727944837,-4420204881233,783230723181,1567104572984,-310725834317,-136889579595,18802929135,150026993491,-48880337183],[1000000000000000,-17897571323875,56611555136713,23294894892760,-25053464361728,16334812700526,1475973561502,-7884052293601,1735713271645,1355055356107,-641156989156,84815614551,-43899061736,-76772258985,92695880000,-20336473224,-50696195011,5881039473,6564313707,-5389241703,-4869862608,1157420451]]
    values=curve(a,q)
    controls=[]
    for j in range(-3,260):
        start=min(249,max(0,j-3))
        c=coeff(j-start)
        controls.append([dot(c,col)//1 for col in tr(values[start:start+8])])
    require(len(controls)==263)
    count=0
    for a in range(8):
        for i in range(a,len(controls)-7+a):
            require(det(controls[:a]+controls[i:i+8-a])>0)
            count+=1
    print('Positive edge minors:',count,flush=True)
    val=[[x*S//D for x in row] for row in values]
    # Spline control vectors for the two half-cells. Scale 5040*D.
    rows=[[basis(k,j) for j in range(8)] for k in range(8)]
    require(all(min(r)>=0 and sum(r)==5040 for r in rows))
    spline=[mul(rows,tr(controls[i:i+8])) for i in range(256)]
    require(all(max(map(abs,v))<=3*5040*D for r in spline for v in r))
    return val,spline


def inverse(A):
    # Fraction-free Gauss-Jordan; the output only selects candidate maps.
    n=len(A)
    B=[list(row)+[int(i==j) for j in range(n)] for i,row in enumerate(A)]
    den=1
    for i in range(n):
        p=B[i][i]
        require(p>0)
        for j in range(n):
            if i==j:continue
            a=B[j][i]
            for k in range(i+1,2*n):
                B[j][k],rem=divmod(B[j][k]*p-B[i][k]*a,den)
                require(rem==0)
        den=p
    return [row[n:] for row in B],den


def scaled(a,x):
    return [[v*u for v in row] for row,u in zip(a,x)]


def maps(l,r,y,p,q,F):
    """Create candidate maps. Y supplied at scale V; unknown input z is in R^8."""
    # R0 acts on the eight true anchor inner products.
    Pt=tr(scaled(XP,p))
    inv,den=inverse(mul(Pt,tr(XP)))
    raw=mul(mul(tr(F),Pt),inv)
    transfer=[[v*D*R//(den*S) for v in row] for row in raw]
    require(sum(sum(map(abs,row)) for row in transfer)<=B_LIMIT*R)
    # Difference between curve samples and transferred coordinates, scale D*R.
    E=[[x*(D//S)*R-v for x,v in zip(a,b)] for a,b in zip(F,mul(XP,transfer))]
    phi=scaled(F[2*l:2*r+1:2],[D//S*R]*len(q))
    h=scaled(phi,q)
    k=mul(tr(h),tr(phi))
    b=mul(tr(scaled(E,p)),tr(E))
    inv,den=inverse([[x+v for x,v in zip(r0,r1)] for r0,r1 in zip(k,b)])
    raw=mul(inv,h)
    m1=[[v*(D*R)*R//den for v in row] for row in raw]
    m2=[[v*t*(D*R)*R//(den*V) for v,t in zip(row,y)] for row in raw]
    require(sum(sum(map(abs,row)) for row in m1+m2)<=A_LIMIT*R)
    return transfer,m1,m2

DEN=18*36*V*105*128
SPL=5040*D

def split(rows):
    """Degree-seven control rows -> both halves, multiply scale by 128."""
    a,b=[],[]
    for k in range(8):
        a.append([x<<(7-k) for x in rows[0]])
        b.append([x<<(7-k) for x in rows[-1]])
        rows=[[x+y for x,y in zip(u,v)] for u,v in zip(rows,rows[1:])]
    return a+b[-2::-1]


def product(v,y):
    # Elevate a cubic times a cubic directly to degree seven.
    out=[]
    for k in range(8):
        row=[0]*8
        for i in range(4):
            for j in range(max(0,k-i-1),min(3,k-i)+1):
                w=comb(3,i)*comb(3,j)*(105//comb(7,k))
                for t,x in enumerate(v[i]):
                    row[t]+=w*(36*V)*x
                    row[t+4]+=w*y[j]*x
        out.append(row)
    return split(out)


def pair_gram(l,r,transfer,a,b):
    g=[line[l:r+1] for line in G[l:r+1]]
    ca=mul(g,a)
    cb=mul(g,b)
    m1=mul(a,tr(ca))
    m2=mul(b,tr(cb))
    gram=[[u+v for u,v in zip(x,y)] for x,y in zip(m1,m2)]
    # Squared Hilbert-Schmidt norm of Z * transfer * (anchor adjoints).
    q=mul(mul(tr(transfer),gram),tr(transfer))
    hs=Q(sum(dot(a,b) for a,b in zip(GA,q)),D**2*R**4)
    return gram,ca,cb,root(hs+Q(1,10**6))


def prepare(S0):
    blocks=[]
    for i in range(128):
        require(S0[2*i][-1]==S0[2*i+1][0])
        # Use 129 grid nodes on the whole interval.
        p,v=stencil(i,129)
        data=product(v,[0]*4)
        require(all(sum(map(abs,r[:4]))<=2*DEN for r in data))
        grid=mul([r[:4] for r in data],tr(X[p:p+4]))
        block=S0[2*i]+S0[2*i+1][1:]
        blocks.append((block,grid))
    return blocks


def form(A,x):
    return sum(v*dot(row,x) for row,v in zip(A,x))


def certified(row,curve,blocks):
    l,r,a0,b0,y,p,q=row
    require(0<=l<r<=128 and 0<=a0<=b0<=128)
    require(len(p)==257 and len(y)==len(q)==r-l+1 and len(y)>=5)
    require(all(type(v)==int for v in y+p+q))
    require(min(q)>0 and min(p)>=0)
    T,A,B=maps(l,r,y,p,q,curve)
    gram,ca,cb,hs=pair_gram(l,r,T,A,B)
    yrows=hermite(y) # by linearity its controls have scale 36*V
    require(all(max(map(abs,v))<=2*36*V for v in yrows))
    ranges=[(min(v),max(v)) for v in yrows]
    # Predicted ordinates R^8 -> H direct sum; two distinct error tests.
    loc=glob=0
    for k in range(128):
        if not(l<=k<r or a0<=k<b0):continue
        values,features=blocks[k]
        if l<=k<r:
            i,vr=stencil(k-l,r-l+1)
            coeffs=product(vr,yrows[k-l])
            vg=[sub[l+i:l+i+4] for sub in G[l+i:l+i+4]]
        require(len(values)==len(features)==15)
        for j,(s,x) in enumerate(zip(values,features)):
            # Delta coordinates use common scale D*DEN*R*5040.
            diff=[v*(DEN*R)-5040*dot(rr,x) for v,rr in zip(s,T)]
            require(max(map(abs,diff))<=D*DEN*R*5040)
            glob=max(glob,form(gram,diff))
            if not l<=k<r:continue
            v=coeffs[j]
            c1,c2=v[:4],v[4:]
            require(sum(map(abs,c1))<=2*DEN and sum(map(abs,c2))<=4*DEN)
            raw=form(vg,c1)+form(vg,c2)
            mixed=sum(u*dot(t,s) for t,u in zip(ca[i:i+4],c1))
            mixed+=sum(u*dot(t,s) for t,u in zip(cb[i:i+4],c2))
            loc=max(loc,raw*(SPL*R)**2-2*mixed*SPL*R*DEN+form(gram,s)*DEN**2)
    lc=root(Q(loc,D*(DEN*SPL*R)**2)+NOISE)+3*rest
    gl=root(Q(glob,D*R**2*(D*DEN*R*5040)**2)+NOISE)+hs*rest
    return lc,gl,ranges

def cap(lc,gl,ranges):
    if not ranges:return {}
    lam=min(E_LOCAL/lc,E_LIFT/gl)
    if lam<=1:return {}
    x,y=lam.as_integer_ratio()
    x2,y2=x*x,y*y
    a=min(x for x,y in ranges)
    b=max(y for x,y in ranges)
    out=set()
    for i,(_,u) in enumerate(ranges):
        for j in range(i+84,len(ranges)):
            v=ranges[j][0]
            w=v-u
            bias=max(abs(a+v),abs(b+u))
            if w>0 and (x2-y2)*(x2*w*w-y2*(72*V)**2)>=x2*y2*bias*bias:
                out.add((i,j))
    return out


def short(row,curve,blocks):
    require(row[:4]==[0,128,0,128] and all(x==0 for x in row[4]))
    lc,gl,_=certified(row,curve,blocks)
    # Include every translate of the rank-six local space on 84 grid cells.
    pat=(0,8,24,42,60,77,84)
    err=max(projection([k+i for i in pat],adjacent(7),k,k+84) for k in range(45))
    print('Rank-six local bound',decimal(err,True))
    print('Small-support local / transfer',decimal(root(lc*lc+err*err),True),decimal(gl,True))
    require(lc*lc+err*err<=E_LOCAL**2 and gl<=E_LIFT)


def universe():
    return {(i,j,k) for i in range(44) for j in range(i+84,128)
             for k in range(128) if k<=i or k>j}


def check(row,curve,blocks):
    lc,gl,ranges=certified(row,curve,blocks)
    l,r,a,b=row[:4]
    mask=set(range(l,r))|set(range(a,b))
    result={(l+i,l+j,k) for i,j in cap(lc,gl,ranges)
            for k in mask if k<=l+i or k>l+j}
    return result,lc,gl

def main():
    require(E_LOCAL+E_LIFT==Q(1,1000))
    F,S0=positive_curve()
    blocks=prepare(S0)
    data=json.loads((HOME/'verify_circuits.json').read_text(encoding='utf8'))
    short(data[0],F,blocks)
    remaining=universe()
    initial=len(remaining)
    require(initial==29370)
    print('Long templates:',len(data)-1,flush=True)
    for i,row in enumerate(data[1:],1):
        covered,lc,gl=check(row,F,blocks)
        require(covered)
        remaining-=covered
        if i%50==0 or i==len(data)-1:
            print('After',i,'templates:',len(remaining),'uncovered',flush=True)
    if remaining:print('First omissions:',sorted(remaining)[:10])
    require(not remaining)
    print('Triples covered:',initial)
    print('Certified for <=8 signed runs and W8 U z=0: C7(z) <= 0.001 ||z||_1.')


if __name__=='__main__':
    main()
