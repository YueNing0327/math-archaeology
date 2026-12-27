"""Scale proposals and height hints for six-large. No external proof input."""
import math
import argparse
from functools import lru_cache
from make_cells import HERE,S,HINT,I,one,q,count,certify
from make_nine import ln
from make_hex_kernel import TABLE

A,alpha,F=q(11700),q(650),q(20472)/q(10000)
rho=q(157)/(q(2000)*ln)
p=I(7916330*10**36,7916331*10**36)
gamma=one-one/p
steps=[0,125,250,375,500,625,750,1000,1250,1500,2000,3000,4000,5000,6000,7000,
       7500,8000,8250,8500,8625,8750,8875,9000,9125,9250,9375,9500,9625,9750,10000]
scales=[0]+[5*i for i in list(range(88,123))+[126,130,140,150,160,180,200]]
modes=[(0,115)]+[(m,m) for m in range(0,321,20)]
unit=S//HINT

def dec(t):
    return I(t*unit,t*unit)

def lo(v):
    return v.lo//unit

def branch(F,a,D,s,L,N,k,g,l,r,h):
    u,w,t=one+a,F*(one+a),q(2000)*k
    if w.hi<=t.lo or D.hi<=g.lo:
        y=r
    elif t.hi<w.lo and g.hi<D.lo:
        root=t*(a+g)/((w-t)*(D-g))
        y=-((-l).cap(-r.cap(root)))
    else:
        return False
    Q=D*y+(one-y)*g
    peak=w*(u/(a+Q)).log(h)+t*y.log(h)
    if peak.hi>s.lo:
        return False
    if g.lo:
        h.extend([(0,0),(0,0)])
        return True
    left=w*(u/(a+D*l)).log(h)
    right=w*(u/(a+D*r)).log(h)
    return max((left-L/rho*(one-l)).hi,(right-L/rho*(one-r)).hi,(left-N/rho).hi)<=s.lo


@lru_cache(maxsize=50000)
def coeff(z,scale):
    h=[]
    eta=q(scale)
    t=((one/z).log(h)*p).exp()
    X=((one+t).log(h)*gamma).exp()
    H=(X/z-t)/gamma
    a,a0,L=(one-H).low(),(one-F*H).low(),(one-(one+rho)*F*H).low()
    T=alpha*A*X/z
    if scale:
        x=((eta*A/z).log(h)*p).exp()
        W=T*(one-((one+one/x).log(h)*-gamma).exp())/gamma
        D=q(350)*X+alpha*(X/((one+x).log(h)*gamma).exp())
        s=alpha*X*x.low()/(eta*((one+x.low()).log(h)*gamma).exp())-t
    else:
        x=W=q(0)
        D=q(350)*X
        s=T-t
    return h,a,a0,L,D.low(),s.low(),T,W,x

def check(z,l,r,pick):
    if pick is None:
        return
    scale,(m1,m2)=pick
    md,mg=q(m1),q(m2)
    try:
        logs,a,a0,L,D,s,T,W,x=coeff(z,scale)
        if min(a.lo,a0.lo,L.lo,D.lo,s.lo)<=0:
            return
        rows=[]
        for idx,(cap,C,d) in enumerate(TABLE):
            if not scale and cap>=0:
                continue
            if cap>0 and (q(cap)*x).lo<S:
                continue
            wt=W if cap<0 else T
            N=(L-q(C)*wt+q(d)*(q(300)*wt).cap(l*md)).low()
            rows.append((N.lo,idx))
        best,tag=max(rows)
        if best<=0:
            return
        N=I(best,best)
        h=[]
        if l.lo:
            logL=l.log(h)
            k0=lo(L+mg*(one-l)/(-logL))
            if k0*unit<=L.lo:
                k0=0
            k=dec(k0) if k0 else L
            avail=a0*(one+D*l/a0).log(h)-mg*(one-l)-md*l
            if avail.lo<0:
                return
            pool=(L.cap(N/(one-l))+q(2000)*rho*k*logL/(one-l))/(one+q(2000)*rho)
            e=dec(max(0,min(lo(avail/(one-l)),lo(F*a),lo(pool))))
            if ((one-l)*mg+l*md+e*(one-l)).hi>(a0*(one+D*l/a0).log([])).lo:
                return
            pay=a*(one-(-(r*e/(F*a))).exp())
            g=dec(max(0,min(HINT//2,lo(pay/r))))
        else:
            if m2:
                return
            k,k0,g,e=L,0,q(0),q(0)
            h.extend([(0,0),(0,0)])
        if not branch(F,a,D,s,L,N,k,g,l,r,h):
            return
        if md.lo and not branch(one,a,D,s-q(2000)*md,L,N,k,g,l,r,h):
            return
        vals=[lo(md),lo(mg),k0,lo(e),lo(g)]
        return [(lo(q(scale)),lo(q(scale))),(tag,tag)]+logs+[(n,n) for n in vals]+h
    except ArithmeticError:
        return

def suggest(z,l,r):
    # This floating-point score only chooses candidates for check.
    p,f,rho=7.916331,2.0472,.157/math.log(4)
    t=z**-p
    X=(1+t)**(1-1/p)
    H=(X/z-t)/(1-1/p)
    a,a0,L=1-H,1-f*H,1-(1+rho)*f*H
    T=.65*11.7*X/z
    u=1+a
    R=(1-l)/(-math.log(l)) if l else 0
    best=None
    value=-math.inf
    for eta in scales:
        if eta:
            x=(eta*.0117/z)**p
            Y=X/(1+x)**(1-1/p)
            D=.35*X+.65*Y
            s=650*x*Y/eta-t
            W=T*(1-(1+1/x)**(1/p-1))/(1-1/p)
            c,d=.623,.69
            for Q,C,V in TABLE[1:-1]:
                if Q*x>=1000.5:
                    c,d=C*.001,V*.001
                    break
        else:
            D,s,W,c,d=.35*X,T-t,0,0,0
        reserve=a0*math.log1p(D*l/a0)
        for m1,m2 in modes:
            md,mg=m1/1000,m2/1000
            rem=reserve-mg*(1-l)-md*l
            if rem<0:
                continue
            N=L-min(c*T-d*min(.30*T,l*md),.974*W-.40*min(.30*W,l*md))
            if N<=0:
                continue
            k=L+mg*R
            e=max(0,min(rem/(1-l),f*a,(min(L,N/(1-l))-2*rho*k/R)/(1+2*rho))) if l else 0.
            g=-a*math.expm1(-r*e/(a*f))/r

            def branchCost(w):
                den=(w-2*k)*(D-g)
                b=r if den<=0 or D<=g else min(r,max(l,2*k*(a+g)/den))
                def tcost(q):
                    return w*math.log(u/(a+D*q+g*(1-q)))
                cost=tcost(b)+2*k*math.log(b)
                if g==0:
                    cost=max(cost,tcost(l)-min(N,L*(1-l))/rho,tcost(r)-L*(1-r)/rho)
                return cost
            score=min(N,s-branchCost(f*u),s-2*md-branchCost(u) if md else s)
            if score>value:
                best,value=(eta,(m1,m2)),score
    return best

def solve(left,right):
    l,r=dec(left*10**10),dec(right*10**10)
    prev=None
    def visit(z,d):
        nonlocal prev
        for cand in (prev,None):
            if cand is None:
                cand=suggest((z.lo+z.hi)/(2*S),left/10000,right/10000)
            h=check(z,l,r,cand)
            if h:
                prev=cand
                return h
        if d>22:
            raise ValueError("not covered",left,right,z.lo/S,z.hi/S,cand)
        return ("splitZ",*(visit(u,d+1) for u in z.children()))
    return visit(I(q(2780).lo,20*S),0)

def generate(emit):
    parts=[]
    header="""import JointEntropy.HexHighCells

/-! Scale witnesses and log hints. Both children and all endpoints are checked. -/
namespace JointEntropy.Hex.Check
open JointEntropy.Cert

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private def guess (a b : ℤ) : I := ⟨a * 10^28, b * 10^28, true⟩

"""
    used=0
    sizes=[]
    for l,r in zip(steps,steps[1:]):
        t=solve(l,r)
        n=count(t)
        sizes.append(n)
        if not parts or used+n>138:
            parts.append("")
            used=0
        used+=n
        def knot(x):
            return f"⟨{x}*10^38,{x}*10^38,true⟩"
        parts[-1]+=certify(t,f"high_{l}_{r}",f"(highTest {knot(l)} {knot(r)})",
                           "(bounds 2780 20000)","exponents")
    print("six large",sum(sizes),sizes,len(parts))
    if emit:
        imports=[]
        for i,part in enumerate(parts):
            name=f"CellsHexHigh{i}"
            (HERE/(name+".lean")).write_text(header+part+"end JointEntropy.Hex.Check\n",encoding="utf8")
            imports.append("import JointEntropy."+name)
        (HERE/"CellsHexHigh.lean").write_text("\n".join(imports)+"\n",encoding="utf8")

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--emit",action="store_true")
    generate(parser.parse_args().emit)

