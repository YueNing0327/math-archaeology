"""Independent all-radius oracle. Enumerate activation masks and moving vertices.
Does not import radius.py. Only for small networks; raises if the work bound is exceeded.
"""
from __future__ import annotations
from fractions import Fraction as Q
from itertools import combinations,product
from math import comb,lcm,factorial
from pathlib import Path
import argparse,json

def require(b,msg='invalid certificate'):
    if not b:raise ValueError(msg)

def lin(A,X,b=0):
    return b+sum(a*x for a,x in zip(A,X,strict=True))

def value(row,t):
    return row[0]*t+row[1]

def cmp0(row,lo,hi):
    return value(row,lo)>=0 and (value(row,hi)>=0 if hi is not None else row[0]>=0)

def read(doc):
    data=(doc['inputs'],[[Q(x) for x in row] for row in doc['W']],list(map(Q,doc['a'])),
          [[Q(x) for x in row] for row in doc['U']],list(map(Q,doc['b'])),list(map(Q,doc['v'])),Q(doc['c']))
    n,W,a,U,b,v,c=data
    require(all(len(w)==n for w in W) and all(len(u)==len(a) for u in U))
    require(len(a)==len(W) and len(b)==len(U)==len(v) and n>0)
    return data

def forms(data,mask,best):
    n,W,a,U,b,v,c=data
    conditions=[]
    for j in range(n):
        e=[int(i==j) for i in range(n)]
        conditions.append((*e,1,0))
        conditions.append((*[-w for w in e],1,0))
        if j!=best:conditions.append((*(int(i==best)-int(i==j) for i in range(n)),0,0))
    def active(rows,pattern):
        y=[]
        for row,on in zip(rows,pattern,strict=True):
            y.append(row if on else (0,)*(n+2))
            conditions.append(row if on else tuple(-v for v in row))
        return y
    def expand(v,rows,c):
        return tuple(lin(v,(r[i] for r in rows),c if i==n+1 else 0) for i in range(n+2))
    first=active([(*w,0,h) for w,h in zip(W,a)],mask[:len(W)])
    second=active([expand(u,first,t) for u,t in zip(U,b)],mask[len(W):])
    delta=list(expand(v,second,c));delta[best]-=1
    return conditions,delta

def solve_eq(rows,n):
    if n==1:
        a,b,c=rows[0]
        if a:return ((Q(-b,a),Q(-c,a)),)
        return None
    if n==2:
        (a,b,c,d),(e,f,g,h)=rows
        m=a*f-b*e
        if not m:return None
        return ((Q(b*g-c*f,m),Q(b*h-d*f,m)),(Q(c*e-a*g,m),Q(d*e-a*h,m)))
    T=[list(map(Q,r)) for r in rows]
    for i in range(n):
        k=next((j for j in range(i,n) if T[j][i]),None)
        if k is None:return None
        T[i],T[k]=T[k],T[i]
        a=T[i][i]
        T[i]=[x/a for x in T[i]]
        for j,row in enumerate(T):
            if i==j or not row[i]:continue
            T[j]=[x-row[i]*y for x,y in zip(row,T[i])]
    return tuple((-r[-2],-r[-1]) for r in T)

def on_line(row,v):
    m,b=row[-2:]
    for i,(u,t) in enumerate(v):
        if row[i]:m+=row[i]*u;b+=row[i]*t
    return m,b

def domain(conditions,v):
    L,H=Q(0),None
    for row in conditions:
        m,b=on_line(row,v)
        if not m:
            if b<0:return None
        elif m>0:L=max(L,Q(-b,m))
        elif H is None or Q(-b,m)<H:H=Q(-b,m)
        if H is not None and L>H:return None
    return L,H

def direct(data,x,zero=False):
    n,W,a,U,b,v,c=data
    h=[lin(w,x,0 if zero else bias) for w,bias in zip(W,a)]
    y=[max(0,w) for w in h]
    g=[lin(u,y,0 if zero else bias) for u,bias in zip(U,b)]
    return lin(v,[max(0,w) for w in g],0 if zero else c),tuple(r>0 for r in h+g),x.index(max(x))

def verify(doc,report,limit=1000000):
    data=read(doc)
    n,W,a,U,b,v,c=data
    require(report['shape']==[n,len(a),len(b)])
    p,q=len(a),len(b)
    require(p+q<=30 and n*(2**(p+q))*comb(3*n-1+p+q,n)<=limit,'vertex verification budget exceeded')
    supplied=[];proofs=[];prev=(Q(0),None)
    for s in report['curve']:
        L=Q(s['start']);H=None if s['stop'] is None else Q(s['stop'])
        k,h=Q(s['slope']),Q(s['intercept'])
        require(L==prev[0] and (H is None or L<H) and k>=0 and k*L+h>=0,'curve interval')
        require(prev[1] is None or k*L+h==prev[1],'discontinuity')
        A=list(map(Q,s['x0']));B=list(map(Q,s['x1']))
        require(len(A)==len(B)==n,'input width')
        sign=s['sign'];require(sign in (-1,1))
        points=list(zip(B,A))
        proofs.append((points,(k*sign,h*sign),[]))
        supplied.append((L,H,(k,h)))
        prev=H,(k*H+h if H is not None else None)
    require(supplied and prev[0] is None,'last interval missing')
    # No ray generation or envelope merging: enumerate vertices in each slice.
    nboxes=nvertices=0
    for mask in product((False,True),repeat=p+q):
        for best in range(n):
            C,e=forms(data,mask,best);nboxes+=1
            C=list(dict.fromkeys(r for r in C if any(r)))
            for pts,expected,domains in proofs:
                if on_line(e,pts)!=expected:continue
                segment=domain(C,pts)
                if segment is not None:domains.append(segment)
            allowed=[r for r in C if any(r[:-2])]
            seen=set()
            for equations in combinations(allowed,n):
                vtx=solve_eq(equations,n)
                if vtx is None or vtx in seen:continue
                seen.add(vtx)
                ran=domain(C,vtx)
                if ran is None:continue
                nvertices+=1
                L,H=ran
                row=on_line(e,vtx)
                for lo,hi,g in supplied:
                    l=max(L,lo)
                    r=hi if H is None else H if hi is None else min(H,hi)
                    if r is not None and l>r:continue
                    require(abs(value(row,l))<=value(g,l),'larger vertex on left')
                    if r is not None:require(abs(value(row,r))<=value(g,r),'larger vertex on right')
                    else:require(abs(row[0])<=g[0],'larger recession slope')
    require(nvertices>0)
    # A straight witness may pass through multiple activation masks in a row.
    for (L,H,_),(_,_,valid) in zip(supplied,proofs):
        far=L
        for lo,hi in sorted(valid,key=lambda p:p[0]):
            if lo>far:break
            if hi is None:
                far=None
                break
            far=max(far,hi)
        require(far is None or H is not None and far>=H,'invalid or incomplete witness')
    k,h=supplied[-1][2]
    require(Q(report['slope'])==k and report['bounded']==(k==0) and report['exact']==(k==h==0))
    require(report['global_error']==(str(h) if k==0 else None))
    u=list(map(Q,report['leading_witness']))
    require(max(map(abs,u))<=1 and abs(direct(data,u,True)[0]-max(u))==k)
    C=abs(c)+lin(map(abs,v),[lin(map(abs,row),map(abs,a),abs(z)) for row,z in zip(U,b)])
    require(Q(report['bias_bound'])==C)
    def bound(R):return value(next(g for L,H,g in supplied if L<=R and (H is None or R<=H)),R)
    def test_point(r):
        x=list(map(Q,r['input']));t=Q(r['radius']);y=direct(data,x)[0]
        require(max(map(abs,x))<=t and y==Q(r['predicted']) and max(x)==Q(r['maximum']))
        require(abs(y-max(x))==Q(r['error'])==bound(t))
        return t
    for z in report['queries']:test_point(z)
    for z in report['tolerances']:
        E=Q(z['tolerance']);ans=z['range']
        require(ans in ('all','closed','empty'))
        accept=bound(z['gate']['test_radius'])<=E
        require(accept==(ans=='all')==bool(k==0 and h<=E))
        if ans=='empty':require(test_point(z['failure'])==0 and bound(0)>E)
        if ans=='closed':
            B=test_point(z['boundary'])
            require(Q(z['last'])==B and bound(B)==E)
            require(any(l<=B and (r is None or B<r) and g[0]>0 for l,r,g in supplied))
            require(test_point(z['failure'])>B and Q(z['failure']['error'])>E)
    return dict(checked=True,patterns=nboxes,vertices=nvertices,segments=len(supplied))

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('network',type=Path);ap.add_argument('certificate',type=Path)
    ap.add_argument('--limit',type=int,default=1000000)
    args=ap.parse_args()
    try:print(json.dumps(verify(json.loads(args.network.read_bytes()),json.loads(args.certificate.read_bytes()),args.limit)))
    except (ValueError,KeyError,TypeError,OSError) as e:ap.error(str(e))
