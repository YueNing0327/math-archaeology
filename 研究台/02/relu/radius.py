"""Exact all-radius maximum-error envelope for two-hidden-layer ReLU vs max.
Python 3.11+, standard library only. SPDX-License-Identifier: Apache-2.0.
"""
from __future__ import annotations
from collections import Counter
from fractions import Fraction as F
from itertools import product,combinations
from math import factorial,lcm,gcd
from pathlib import Path
import argparse,json,re

def check(ok,msg):
    if not ok:raise ValueError(msg)

def rational(v):
    if type(v) is int or isinstance(v,F):return F(v)
    if not isinstance(v,str) or not re.fullmatch(r'-?(0|[1-9]\d*)(?:/[1-9]\d*|\.\d+)?',v):
        raise ValueError('use integers or strings like "-3/5", "1.25"')
    return F(v)

def dot(a,x):
    return sum(v*b for v,b in zip(a,x,strict=True))

def base(a):
    return lcm(*(q.denominator for q in a))

def ints(a,d):
    return tuple(int(q*d) for q in a)

class Network:
    """Integer-scaled rows. A ray is (scale, radius, input...)."""
    def __init__(self,d):
        check(isinstance(d,dict) and set(d)=={'inputs','W','a','U','b','v','c'},'fields: inputs,W,a,U,b,v,c')
        n=d['inputs']
        check(type(n)is int and n>=1,'positive input dimension needed')
        def vector(v,k):
            check(type(v)is list and len(v)==k,'wrong vector dimension')
            return list(map(rational,v))
        check(type(d['W'])is list and type(d['U'])is list,'matrices required')
        p,q=len(d['W']),len(d['U'])
        W=[vector(r,n) for r in d['W']];U=[vector(r,p) for r in d['U']]
        a,b,v=vector(d['a'],p),vector(d['b'],q),vector(d['v'],q)
        c=rational(d['c'])
        d1=lcm(base(a),*map(base,W));d2=lcm(base(b),*map(base,U));d3=base(v+[c])
        self.n,self.p,self.q=n,p,q
        self.W,self.a=[ints(w,d1) for w in W],ints(a,d1)
        self.U,self.b=[ints(u,d2) for u in U],ints(b,d1*d2)
        self.v,self.c=ints(v,d3),int(c*d1*d2*d3)
        self.scales=d1,d2,d3
        self.D=d1*d2*d3
        self.C=F(abs(self.c)+dot(map(abs,self.v),[abs(t)+dot(map(abs,u),map(abs,self.a))
                    for u,t in zip(self.U,self.b)]),self.D)
        self.H=max([1]+[abs(t) for w in self.W for t in w]+[dot(map(abs,u),(abs(w[i]) for w in self.W))
            for u in self.U for i in range(n)])
        self.B=max([0]+list(map(abs,self.a))+[abs(t)+dot(map(abs,u),map(abs,self.a))
            for u,t in zip(self.U,self.b)])

    def gate(self,E):
        """Single finite box certifying a specified nonnegative global tolerance."""
        E=rational(E);check(E>=0,'negative tolerance')
        k=factorial(self.n-1)*self.H**(self.n-1)
        bound=factorial(self.n+1)*self.H**self.n*self.B
        threshold=int(self.D*k*(E+self.C))+1
        return dict(scales=self.scales,coefficient=self.H,constant=self.B,
                    positive_slope_lower=str(F(1,self.D*k)),vertex_radius=bound,
                    escape_radius=threshold,test_radius=max(bound,threshold))

    def evaluate(self,y):
        z,r,*x=y
        h=[dot(w,x)+t*z for w,t in zip(self.W,self.a)]
        a=[max(0,u) for u in h]
        g=[dot(u,a)+t*z for u,t in zip(self.U,self.b)]
        b=[max(0,u) for u in g]
        return h+g,F(dot(self.v,b)+self.c*z,self.D)-max(x)

    def run(self,x):
        return self.evaluate((1,0,*x))[1]+max(x)

def seed(n):
    rays={(1,0)+(0,)*n:(1<<(2*n+1))-2}
    for x in product((-1,1),repeat=n):
        ys=(0,1,*x)
        rays[ys]=1+sum(1<<(2*i+(1 if y==1 else 2)) for i,y in enumerate(x))
    return rays

def plane(rays,L,idx,dense):
    """Bisect a cone, keeping all new extreme rays.
    Bit i records membership on constraint i. The optional dense mode
    keeps every opposite pair, including nonextremal crossings.
    """
    up=[];down=[];equal=[]
    for a in rays:
        w=L(a)
        if w>0:up.append((a,w))
        elif w<0:down.append((a,w))
        else:equal.append(a)
    if not down:return rays,None
    if not up:return None,rays
    mark=1<<idx
    common={a:rays[a]|mark for a in equal}
    masks=tuple(rays.values())
    for a,p in up:
        for b,q in down:
            wall=rays[a]&rays[b]
            if not dense and sum(m&wall==wall for m in masks)>2:continue
            h=tuple(p*y-q*x for x,y in zip(a,b))
            g=gcd(*h)
            check(g>0,'zero intersection in pointed cone')
            common[tuple(c//g for c in h)]=wall|mark
    return (common|{a:rays[a] for a,p in up},common|{a:rays[a] for a,p in down})

def pieces(net,limit,dense):
    """Generate normalized ray pairs; yields (line domain, line of signed error,
    x-intercept, x-slope). Crossings are by exact integer arithmetic."""
    cache={}
    def ev(x):
        if x not in cache:cache[x]=net.evaluate(x)
        return cache[x]
    check(2**min(net.n,62)+1<=limit and net.n<=10,'initial cone too large')
    cells=[(seed(net.n),0)]
    work=len(cells[0][0]);n=net.n
    index=2*n+1
    for stage in range(n-1+net.p+net.q):
        refined=[]
        for rays,best in cells:
            check(work+len(rays)**2<=limit,'cell budget exhausted; no optimum claimed')
            if stage<n-1:
                challenger=stage+1
                fn=lambda x:x[2+challenger]-x[2+best]
            else:
                challenger=best
                fn=lambda x:ev(x)[0][stage-(n-1)]
            hi,lo=plane(rays,fn,index,dense)
            if hi is not None:refined.append((hi,challenger))
            if lo is not None:refined.append((lo,best))
            work+=len(rays)**2
        index+=1
        cells=refined
    lines={};finite=set();rec=set();pairs=0
    for rays,best in cells:
        for x in rays:
            if x[0]:finite.add(x)
            else:rec.add(x)
            check(x[2+best]==max(x[2:]),'wrong winning coordinate')
        for a,b in combinations(rays,2):
            pairs+=1
            check(work+pairs<=limit,'pair budget exhausted; no optimum claimed')
            det=a[0]*b[1]-a[1]*b[0]
            if not det:continue
            if det<0:a,b,det=b,a,-det
            L=F(a[1],a[0]);U=F(b[1],b[0]) if b[0] else None
            e,g=ev(a)[1],ev(b)[1]
            h=(b[1]*e-a[1]*g)/det;k=(a[0]*g-b[0]*e)/det
            for sign in (1,-1):
                key=(L,U,sign*k,sign*h)
                if key in lines:continue
                x0=tuple(F(b[1]*v-a[1]*w,det) for v,w in zip(a[2:],b[2:]))
                x1=tuple(F(a[0]*w-b[0]*v,det) for v,w in zip(a[2:],b[2:]))
                lines[key]=(x0,x1,sign)
    D,unit=max((abs(ev(x)[1])/x[1],tuple(F(v,x[1]) for v in x[2:])) for x in rec)
    V=max(F(x[1],x[0]) for x in finite)
    check(D==0 or D*net.D*factorial(n-1)*net.H**(n-1)>=1,'positive slope threshold')
    if not dense:check(V<=factorial(n+1)*net.H**n*net.B,'vertex threshold')
    report=dict(cells=len(cells),finite_rays=len(finite),directions=len(rec),
                ray_pairs=pairs,segments=len(lines),work=work+pairs)
    return [(*key,*v) for key,v in lines.items()],D,unit,V,report

def merge(a,b):
    """Upper envelope of two lists of pieces with disjoint open interiors."""
    cuts=sorted({z for line in a+b for z in line[:2] if z is not None})
    i=j=0;ans=[]
    def add(l,r,line):
        if ans and ans[-1][1]==l and ans[-1][2:]==line[2:]:
            ans[-1]=(ans[-1][0],r,*line[2:])
        else:ans.append((l,r,*line[2:]))
    for l,r in zip(cuts,cuts[1:]+[None]):
        while i<len(a) and a[i][1] is not None and a[i][1]<=l:i+=1
        while j<len(b) and b[j][1] is not None and b[j][1]<=l:j+=1
        A=a[i] if i<len(a) and a[i][0]<=l else None
        B=b[j] if j<len(b) and b[j][0]<=l else None
        if A is None and B is None:continue
        if A is None or B is None:add(l,r,A or B);continue
        if A[2]>B[2]:A,B=B,A
        if A[2]==B[2]:
            add(l,r,A if A[3]>=B[3] else B)
            continue
        t=(A[3]-B[3])/(B[2]-A[2])
        if t<=l:add(l,r,B)
        elif r is not None and t>=r:add(l,r,A)
        else:add(l,t,A);add(t,r,B)
    return ans

def envelope(segments):
    pool=[[line] for line in segments]
    while len(pool)>1:
        pool=[merge(pool[i],pool[i+1]) if i+1<len(pool) else pool[i]
              for i in range(0,len(pool),2)]
    return pool[0]

def box(lines,net,r):
    r=rational(r);check(r>=0,'negative radius')
    left,right,k,b,a,d,sgn=next(row for row in lines if row[1] is None or r<=row[1])
    x=tuple(u+r*v for u,v in zip(a,d))
    check(max(map(abs,x))<=r and k*r+b==sgn*(net.run(x)-max(x)),'witness mismatch')
    return dict(radius=str(r),error=str(k*r+b),input=list(map(str,x)),
                predicted=str(net.run(x)),maximum=str(max(x)))

def threshold(lines,net,E):
    E=rational(E);gate=net.gate(E)
    if lines[0][3]>E:
        return dict(tolerance=str(E),range='empty',failure=box(lines,net,0),gate=gate)
    for l,r,k,b,*_ in lines:
        if k and (r is None or k*r+b>E):
            edge=(E-b)/k
            check(l<=edge and edge<gate['test_radius'],'wrong finite test')
            return dict(tolerance=str(E),range='closed',last=str(edge),
                        boundary=box(lines,net,edge),failure=box(lines,net,edge+1),gate=gate)
    return dict(tolerance=str(E),range='all',gate=gate)

def solve(doc,radii=(),tolerances=(),limit=3000000,dense=False):
    net=Network(doc)
    lines,D,unit,V,report=pieces(net,limit,dense)
    curve=envelope(lines)
    check(curve[0][0]==0 and curve[-1][1] is None and curve[-1][2]==D,'invalid envelope')
    intervals=[];z=F(0);y=curve[0][3]
    for l,r,k,b,a,d,sign in curve:
        check(l==z and k>=0 and k*l+b==y,'broken monotonicity or continuity')
        for radius in (l,(l+r)/2 if r is not None else l+1):
            err=F(box(curve,net,radius)['error'])
            check(abs(err-D*radius)<=net.C,'perturbation mismatch')
        intervals.append(dict(start=str(l),stop=None if r is None else str(r),slope=str(k),
                         intercept=str(b),x0=list(map(str,a)),x1=list(map(str,d)),sign=sign))
        if r is not None:z=r;y=k*r+b
    n,p,q=net.n,net.p,net.q
    lo1=max(0,n*(n-1)//2-4*n//3) if n>=4 else 0
    lo2=(n+(4 if n>=10 else 2)+1)//2
    check(D or p>=lo1 and q>=lo2,'width obstruction violated')
    tail=curve[-1]
    answer=dict(shape=[n,p,q],bias_bound=str(net.C),slope=str(D),
        leading_witness=list(map(str,unit)),global_error=None if D else str(tail[3]),
        bounded=not D,exact=(not D and tail[3]==0),
        lower_widths=[lo1,lo2],obstruction=(p<lo1 or q<lo2),
        stats=report,curve=intervals,
        queries=[box(curve,net,r) for r in radii],
        tolerances=[threshold(curve,net,E) for E in tolerances])
    return answer

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('network',type=Path)
    ap.add_argument('--radii',nargs='*',default=[])
    ap.add_argument('--tolerances',nargs='*',default=[])
    ap.add_argument('--limit',type=int,default=3000000)
    ap.add_argument('--dense',action='store_true',help='keep redundant crossings too')
    a=ap.parse_args()
    try:
        d=json.loads(a.network.read_bytes())
        print(json.dumps(solve(d,a.radii,a.tolerances,a.limit,a.dense),indent=2))
    except (ValueError,ArithmeticError,OSError) as e:ap.error(str(e))
